"""Prepare two common, sequestered 512-target FineWeb panels for all long-run checkpoints.

Requires numpy, pyarrow, and the original GPT-2 tiktoken cache. Use --fetch to
populate the separate public range cache; the default build works offline.
"""
import argparse
import collections
import hashlib
import io
import json
import os
import sys
import time
from pathlib import Path
from urllib.error import URLError
from urllib.request import Request, urlopen

from panels import (DATASET, LENGTH, PACK, ROOT, SOURCE, excluded_ids, read_json,
                    records, sha, store_immutable)

REVISION = "9bb295ddab0e05d785b879661af7260fed5140fc"
SHARD = "sample/10BT/014_00000.parquet"
URL = f"https://huggingface.co/datasets/HuggingFaceFW/fineweb/resolve/{REVISION}/{SHARD}"
SIZE = 574962194
LIMIT = 100 << 20
PREFIX_ROWS = 4096
SALT = "muon-curvature-long768-common-panels-v1"
COUNTS = {"gradient": 32, "calibration": 64, "test": 128}
TOTAL = 2 * sum(COUNTS.values())
DEFAULT_CACHE = ROOT / "tmp/muon-curvature-long768" / REVISION / Path(SHARD).name
OUTPUT = ROOT / "data/experiments/muon_curvature_threshold/long768_v1/panels"
PROBE_192 = OUTPUT.parents[1] / "panels"


class RangeFile(io.RawIOBase):
    """A size-checked read-only object backed by a content-addressed public revision."""

    def __init__(self, cache, fetch):
        self.cache = cache
        self.fetch = fetch
        self.offset = 0
        self.segments = {}
        if fetch:
            self.cache.mkdir(parents=True, exist_ok=True)

    def readable(self):
        return True

    def seekable(self):
        return True

    def tell(self):
        return self.offset

    def seek(self, offset, whence=0):
        self.offset = (0, self.offset, SIZE)[whence] + offset
        if self.offset < 0:
            raise ValueError("negative file position")
        return self.offset

    def read(self, count=-1):
        first = self.offset
        count = SIZE - first if count < 0 else min(count, SIZE - first)
        if count <= 0:
            return b""
        end = first + count - 1
        key = f"{first}-{end}"
        if key not in self.segments and count + sum(v["bytes"] for v in self.segments.values()) > LIMIT:
            raise ValueError("Range budget exceeded; inspect row-group layout")
        path = self.cache / key
        if path.exists():
            data = path.read_bytes()
        else:
            if not self.fetch:
                raise FileNotFoundError(f"Missing pinned public range {key}; run with --fetch")
            req = Request(f"{URL}?range={key}", headers={"Range": f"bytes={key}", "Accept-Encoding": "identity"})
            for attempt in range(3):
                try:
                    with urlopen(req, timeout=45) as response:
                        if response.status != 206 or response.getheader("Content-Range") != f"bytes {key}/{SIZE}":
                            raise ValueError("Server did not return requested pinned shard range")
                        data = response.read(count + 1)
                    break
                except URLError:
                    if attempt == 2:
                        raise
                    time.sleep(2**attempt)
            if len(data) != count:
                raise ValueError("Incomplete public range")
            path.write_bytes(data)
        if len(data) != count:
            raise ValueError("Cached range has unexpected length")
        self.segments[key] = {"bytes": count, "sha256": hashlib.sha256(data).hexdigest()}
        self.offset += count
        return data


def source_rows(source):
    import pyarrow.parquet as pq
    parquet = pq.ParquetFile(source, pre_buffer=False)
    texts = []
    for group in range(parquet.num_row_groups):
        batch = parquet.read_row_group(group, columns=["text"], use_threads=False)
        texts.extend(batch.column(0).slice(0, PREFIX_ROWS - len(texts)).to_pylist())
        if len(texts) == PREFIX_ROWS:
            break
    if len(texts) != PREFIX_ROWS:
        raise ValueError("Source shorter than registered prefix")
    return texts


def gather_exclusions():
    excluded, inputs = excluded_ids()
    index = SOURCE / "documents.jsonl"
    manifest = read_json(SOURCE / "manifest.json")
    if sha(index) != manifest["documents_sha256"]:
        raise ValueError("Training index checksum mismatch")
    excluded.update(row["document_sha256"] for row in records(index))
    inputs[index.relative_to(ROOT).as_posix()] = manifest["documents_sha256"]
    for path in sorted(DATASET.rglob("candidate_pool.json")):
        pool = read_json(path)
        for group in pool.values():
            excluded.update(row["document_sha256"] for row in group)
        inputs[path.relative_to(ROOT).as_posix()] = sha(path)
    old = read_json(PROBE_192 / "audit_three_seeds.json")["panel_file_sha256"]
    old_windows = set()
    for name, expected in old.items():
        path = PROBE_192 / name
        if sha(path) != expected:
            raise ValueError("Old shared exclusion source changed")
        inputs[path.relative_to(ROOT).as_posix()] = expected
        for group in read_json(path)["panels"].values():
            for row in group:
                excluded.add(row["doc_id"])
                old_windows.add(hashlib.sha256(PACK.pack(*row["tokens"])).hexdigest())
    return excluded, inputs, old_windows


def order(doc_id, purpose):
    return hashlib.sha256(f"{SALT}:{purpose}:{doc_id}".encode("ascii")).digest()


def candidates(rows, excluded, prior_windows, enc):
    ordered = {}
    for i, text in enumerate(rows):
        key = hashlib.sha256(text.encode("utf-8")).hexdigest()
        if key not in excluded and key not in ordered:
            ordered[key] = i
    seen = set(prior_windows)
    selected = []
    for key in sorted(ordered, key=lambda k: (order(k, "draw"), k)):
        i = ordered[key]
        tokens = enc.encode_ordinary(rows[i])
        if len(tokens) < LENGTH + 3:
            continue
        offset = 1 + int.from_bytes(order(key, "offset"), "big") % (len(tokens) - LENGTH - 2)
        window = tokens[offset:offset + LENGTH + 1]
        sig = hashlib.sha256(PACK.pack(*window)).hexdigest()
        if sig in seen:
            continue
        seen.add(sig)
        selected.append({"doc_id": key, "source_row": i, "doc_offset": offset,
                         "source_doc_tokens": len(tokens), "tokens": window})
        # Reserve a fixed margin for verbatim spans shared across distinct documents.
        if len(selected) == 2 * TOTAL:
            break
    if len(selected) < TOTAL:
        raise ValueError("Insufficient unique eligible documents")
    return selected


def find_train_matches(candidates_to_check, train):
    """Verify every matching token anchor and its surrounding full 513-token window."""
    import numpy as np
    stream = np.memmap(train, mode="r", dtype="<u2")
    anchors = collections.defaultdict(list)
    lookup = np.zeros(65536, dtype=bool)
    for i, item in enumerate(candidates_to_check):
        tokens = item["tokens"]
        anchor = max(tokens)
        anchors[anchor].append((i, tokens.index(anchor), np.array(tokens, dtype="<u2")))
        lookup[anchor] = True
    found = set()
    chunk = 2**20
    for start in range(0, len(stream), chunk):
        piece = stream[start:start + chunk]
        for at in np.flatnonzero(lookup[piece]):
            for i, offset, window in anchors[int(piece[at])]:
                lo = start + int(at) - offset
                hi = lo + len(window)
                if i not in found and 0 <= lo and hi <= len(stream) and np.array_equal(stream[lo:hi], window):
                    found.add(i)
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=DEFAULT_CACHE)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    parser.add_argument("--fetch", action="store_true", help="only populate public range cache")
    parser.add_argument("--verify-only", action="store_true", help="rebuild and compare locally without writing")
    args = parser.parse_args()
    source = RangeFile(args.cache, args.fetch)
    texts = source_rows(source)
    if args.fetch:
        print("Pinned text rows", len(texts), "total public range bytes", sum(v["bytes"] for v in source.segments.values()))
        return
    os.environ.setdefault("TIKTOKEN_CACHE_DIR", str(ROOT / "data/cache/newton_muon_low_rank/tiktoken"))
    import tiktoken
    sys.path.insert(0, str(ROOT / "code/commands/newton_muon_low_rank"))
    from prepare_fresh_probe import tokenizer_fingerprint
    enc = tiktoken.get_encoding("gpt2")
    fingerprint = tokenizer_fingerprint(enc)
    manifest = read_json(SOURCE / "manifest.json")
    train = SOURCE / "train.bin"
    if (manifest["provenance"]["tokenizer_sha256"] != fingerprint or
            manifest["provenance"]["revision"] != REVISION or
            sha(train) != manifest["files"]["train"]["sha256"] or train.stat().st_size != 2 * 402653185):
        raise ValueError("Unexpected tokenizer, revision, or training stream")
    excluded, indexes, old_windows = gather_exclusions()
    pool = candidates(texts, excluded, old_windows, enc)
    in_train = find_train_matches(pool, train)
    chosen = [r for i, r in enumerate(pool) if i not in in_train][:TOTAL]
    if len(chosen) != TOTAL:
        raise ValueError("Insufficient training-disjoint windows")
    if not args.verify_only:
        args.output.mkdir(parents=True, exist_ok=True)
    cursor = 0
    files = {}
    for panel_id in (1, 2):
        roles = {}
        for name, count in COUNTS.items():
            roles[name] = chosen[cursor:cursor + count]
            cursor += count
        name = f"panel_{panel_id}.json"
        files[name] = store_immutable(args.output / name, {"schema": "muon_curvature_common_panel_v1",
            "panel_id": f"panel_{panel_id}", "sequence_length": LENGTH, "panels": roles}, args.verify_only)
    audit = {"schema": "long768_common_fineweb_panels_v1", "source_url": URL, "source_size": SIZE,
             "source_text_rows": PREFIX_ROWS, "source_sha256_by_inclusive_byte_range": source.segments,
             "range_bytes": sum(v["bytes"] for v in source.segments.values()),
             "salt": SALT, "tokenizer_sha256": fingerprint, "excluded_document_indexes": indexes,
             "excluded_documents": len(excluded), "excluded_step192_windows": len(old_windows),
             "selection": "Ascending salted source-text hash, then independently hash-offset document interior; unique document and window per row.",
             "candidate_windows_examined_against_train": len(pool), "candidate_windows_found_in_train": len(in_train),
             "complete_train_window_check": "Every token-aligned 513-token match in full little-endian uint16 train.bin, including document and read-chunk boundaries.",
             "train_sha256": manifest["files"]["train"]["sha256"], "train_tokens_checked": train.stat().st_size // 2,
             "selected_document_overlap_with_excluded": len({r["doc_id"] for r in chosen} & excluded),
             "selected_unique_docs": len({r["doc_id"] for r in chosen}),
             "selected_unique_windows": len({PACK.pack(*r["tokens"]) for r in chosen}),
             "selected_exact_train_window_overlap": 0, "near_duplicate_check": False,
             "counts_per_panel": COUNTS, "panel_sha256": files}
    store_immutable(args.output / "audit.json", audit, args.verify_only)
    print(json.dumps({k: audit[k] for k in ("selected_unique_docs", "selected_unique_windows", "range_bytes", "panel_sha256")}))


if __name__ == "__main__":
    main()
