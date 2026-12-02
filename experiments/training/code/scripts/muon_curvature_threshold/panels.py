"""Pack independent 512-target-token FineWeb document panels for the frozen step-192 checkpoints."""

import argparse
import hashlib
import heapq
import json
import struct
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "data/datasets"
DATASET = DATA / "newton_muon_low_rank"
SOURCE = DATASET / "online768_v1"
PARENT = DATASET / "online192_v1"
DESTINATION = ROOT / "data/experiments/muon_curvature_threshold/panels"
SEEDS = (20261121, 20261122)
COUNTS = {"gradient": 16, "calibration": 24, "test": 64}
LENGTH = 512
SALT = "muon-curvature-threshold-2026-11-21-v1"
PACK = struct.Struct(f"<{LENGTH + 1}H")


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def records(path):
    with path.open(encoding="utf-8") as stream:
        for line in stream:
            yield json.loads(line)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def rank(doc_id, purpose):
    return hashlib.sha256(f"{SALT}:{purpose}:{doc_id}".encode("ascii")).digest()


def store_immutable(path, contents, verify_only):
    packed = (json.dumps(contents, sort_keys=True, separators=(",", ":")) + "\n").encode()
    if path.is_file():
        if path.read_bytes() != packed:
            raise ValueError(f"existing panel differs from reconstruction: {path}")
    elif verify_only:
        raise FileNotFoundError(path)
    else:
        with path.open("xb") as stream:
            stream.write(packed)
    return hashlib.sha256(packed).hexdigest()


def excluded_ids():
    # All rows in these files, whether labeled train, discovery or confirmation,
    # are excluded. The source extension's training rows are considered separately.
    paths = [PARENT / "documents.jsonl", PARENT / "fresh/documents.jsonl",
             SOURCE / "fresh1024/documents.jsonl", DATASET / "fresh_probe_v3/documents.jsonl",
             DATASET / "confirm1024_v1/documents.jsonl"]
    paths.extend(DATA / "temporal_refresh" / name / "documents.jsonl"
                 for name in ["fineweb_discovery_v1", "fineweb_replication_v2", "fineweb_continuation_v1"])
    seen = set()
    checks = {}
    for path in paths:
        digest = sha(path)
        if digest != read_json(path.parent / "manifest.json")["documents_sha256"]:
            raise ValueError(f"document index checksum mismatch: {path}")
        seen.update(row["document_sha256"] for row in records(path))
        checks[path.relative_to(ROOT).as_posix()] = digest
    later = DATA / "temporal_refresh/fineweb_continuation_v1/probe_later_documents.json"
    seen.update(row["document_sha256"] for row in read_json(later)["documents"])
    checks[later.relative_to(ROOT).as_posix()] = sha(later)
    return seen, checks


def build(output, verify_only, *, seeds=SEEDS, audit_name="audit.json"):
    manifest = read_json(SOURCE / "manifest.json")
    parent_manifest = read_json(PARENT / "manifest.json")
    train = SOURCE / "train.bin"
    docs = SOURCE / "documents.jsonl"
    end = manifest["files"]["train"]["tokens"]
    prefix = parent_manifest["files"]["train"]["tokens"]
    if (sha(train) != manifest["files"]["train"]["sha256"] or
            sha(docs) != manifest["documents_sha256"] or train.stat().st_size != end * 2 or
            manifest["prefix_sha256"] != parent_manifest["files"]["train"]["sha256"] or
            manifest["prefix_tokens"] != prefix):
        raise ValueError("source identity or checkpoint corpus boundary mismatch")
    excluded, exclusion_checks = excluded_ids()
    rows = []
    start_expected = 0
    for row in records(docs):
        if row["partition"] != "train":
            excluded.add(row["document_sha256"])
            continue
        start, size = row["start"], row["tokens"]
        if start != start_expected:
            raise ValueError("non-contiguous training document index")
        start_expected += size
        if start >= prefix and size >= LENGTH + 3 and start + size < end:
            rows.append((row["document_sha256"], start, size))
    if start_expected != end:
        raise ValueError("document index does not cover source")
    rows = [item for item in rows if item[0] not in excluded]
    n = len(seeds) * sum(COUNTS.values())
    # Keep additional ranks in case token-identical windows occur despite distinct documents.
    pool = heapq.nsmallest(3 * n, rows, key=lambda row: (rank(row[0], "draw"), row[0]))
    seen_ids, seen_windows = set(), set()
    selected = []
    with train.open("rb") as stream:
        for doc_id, start, size in pool:
            # Both endpoints of the document are excluded (including separator tokens).
            offset = 1 + int.from_bytes(rank(doc_id, "offset"), "big") % (size - LENGTH - 2)
            stream.seek(2 * (start + offset))
            window = stream.read(PACK.size)
            signature = hashlib.sha256(window).digest()
            if doc_id in seen_ids or signature in seen_windows:
                continue
            tokens = list(PACK.unpack(window))
            if max(tokens) > 50256 or 50256 in tokens:
                raise ValueError("unexpected GPT-2 token or interior EOT")
            seen_ids.add(doc_id)
            seen_windows.add(signature)
            selected.append({"doc_id": doc_id, "source_doc_start": start, "doc_offset": offset,
                             "source_doc_tokens": size, "tokens": tokens})
            if len(selected) == n:
                break
    if len(selected) != n or seen_ids.intersection(excluded):
        raise ValueError("could not form complete, independent panels")
    if not verify_only:
        output.mkdir(parents=True, exist_ok=True)
    hashes = {}
    index = 0
    for seed in seeds:
        panels = {}
        for role, count in COUNTS.items():
            panels[role] = selected[index:index + count]
            index += count
        contents = {"schema": "muon_curvature_document_panels_v1", "seed": seed,
                    "sequence_length": LENGTH, "panels": panels}
        path = output / f"seed_{seed}.json"
        hashes[path.name] = store_immutable(path, contents, verify_only)
    audit = {"schema": "muon_curvature_panels_audit_v1", "document_draw_salt": SALT,
             "draw": "Ascending salted SHA-256 rank of source-text ID, then contiguous assignment by seed and role. One independently hash-offset interior window per document.",
             "eligible_rows": len(rows), "selected_documents": len(seen_ids),
             "selected_unique_token_windows": len(seen_windows),
             "source": train.relative_to(ROOT).as_posix(), "provenance": manifest["provenance"],
             "source_train_sha256": manifest["files"]["train"]["sha256"],
             "source_documents_sha256": manifest["documents_sha256"],
             "source_192_prefix_tokens_excluded": prefix,
             "source_192_prefix_sha256": manifest["prefix_sha256"],
             "excluded_indexes": exclusion_checks, "excluded_document_ids": len(excluded),
             "overlap_with_excluded_by_document_sha256": len(seen_ids.intersection(excluded)),
             "source_scope": "Same historical FineWeb corpus, held out from both step-192 checkpoints. Candidate texts are taken from the longer trajectory's training extension. Exact document/selected-window hashes, no near-duplicate guarantee.",
             "sequence_length": LENGTH, "documents_per_seed": COUNTS, "panel_file_sha256": hashes}
    if seeds != SEEDS:
        audit["source_scope"] = ("Same historical FineWeb corpus, held out from the step-192 "
                                 "training stream. Candidate texts are taken from the longer "
                                 "trajectory's training extension. Exact document/selected-window "
                                 "hashes, no near-duplicate guarantee.")
    store_immutable(output / audit_name, audit, verify_only)
    print(json.dumps({"files": hashes, "documents": audit["selected_documents"],
                      "tokens_per_document": LENGTH, "eligible": len(rows)}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DESTINATION)
    parser.add_argument("--verify-only", action="store_true")
    options = parser.parse_args()
    build(options.output, options.verify_only)
