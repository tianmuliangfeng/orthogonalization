"""Restore the two packed training streams and the five registered measurement panels."""
import argparse
import array
import gzip
import hashlib
import json
import shutil
import sys
import tempfile
from contextlib import ExitStack
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SELECTION = ROOT / "selection"
DATA = ROOT / "data/datasets/newton_muon_low_rank"
EXPERIMENT = ROOT / "data/experiments/muon_curvature_threshold"
sys.path.insert(0, str(ROOT / "code/scripts/muon_curvature_threshold"))
sys.path.insert(0, str(ROOT / "code/commands/newton_muon_low_rank"))
from long_panels import DEFAULT_CACHE, RangeFile, source_rows
from panels import PACK
from prepare_fresh_probe import tokenizer_fingerprint


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def verify(path, expected):
    if file_digest(path) != expected:
        raise ValueError(f"Content mismatch in {path.name}")


def tokenizer(spec):
    import tiktoken
    enc = tiktoken.get_encoding(spec["tokenizer"])
    if tokenizer_fingerprint(enc) != spec["tokenizer_sha256"]:
        raise ValueError("Tokenizer differs from the registered encoding")
    return enc


def copy_prefix(source, destination, length):
    with source.open("rb") as inp, destination.open("wb") as out:
        while length:
            block = inp.read(min(length, 1 << 20))
            if not block:
                raise EOFError(source)
            out.write(block)
            length -= len(block)


def reconstruct_streams(folder, spec):
    from datasets import load_dataset
    enc = tokenizer(spec["provenance"])
    with (folder / "documents.jsonl").open() as index:
        needed = {}
        for line in index:
            doc = json.loads(line)
            needed[doc["document_sha256"]] = (doc["partition"], doc["start"], doc["tokens"])
    provenance = spec["provenance"]
    dataset = load_dataset(provenance["repo"], provenance["config"], revision=provenance["revision"],
                           split="train", streaming=True)
    with ExitStack() as stack:
        files = {}
        for part, entry in spec["files"].items():
            target = stack.enter_context((folder / entry["name"]).open("wb"))
            target.truncate(2 * entry["tokens"])
            files[part] = target
        for example in dataset:
            raw = example["text"]
            slot = needed.pop(hashlib.sha256(raw.encode("utf-8")).hexdigest(), None)
            if slot is None:
                continue
            part, start, length = slot
            ids = enc.encode_ordinary(raw) + [enc.eot_token]
            if len(ids) < length:
                raise ValueError("Registered token count exceeds source document")
            packed = array.array("H", ids[:length])
            if sys.byteorder != "little":
                packed.byteswap()
            files[part].seek(2 * start)
            files[part].write(packed.tobytes())
            if not needed:
                break
    if needed:
        raise ValueError(f"{len(needed)} registered documents were absent from the pinned source")


def prepare_streams(data, existing):
    data.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=data) as scratch:
        work = Path(scratch)
        long = work / "online768_v1"
        short = work / "online192_v1"
        for folder in [long, short]:
            folder.mkdir()
            shutil.copyfile(SELECTION / (folder.name + ".json"), folder / "manifest.json")
        with gzip.open(SELECTION / "documents.jsonl.gz", "rb") as inp, (long / "documents.jsonl").open("wb") as out:
            shutil.copyfileobj(inp, out)
        copy_prefix(long / "documents.jsonl", short / "documents.jsonl", 21512617)
        spec = read(long / "manifest.json")
        short_spec = read(short / "manifest.json")
        for folder in [long, short]:
            verify(folder / "documents.jsonl", read(folder / "manifest.json")["documents_sha256"])
        if existing:
            for entry in spec["files"].values():
                shutil.copyfile(existing / entry["name"], long / entry["name"])
        else:
            reconstruct_streams(long, spec)
        for part, entry in short_spec["files"].items():
            copy_prefix(long / entry["name"], short / entry["name"], 2 * entry["tokens"])
        for folder in [long, short]:
            for entry in read(folder / "manifest.json")["files"].values():
                verify(folder / entry["name"], entry["sha256"])
            output = data / folder.name
            if output.exists():
                for item in folder.iterdir():
                    verify(output / item.name, file_digest(item))
            else:
                folder.rename(output)


def file_digest(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def prepare_panels(data, output, cache, fetch):
    enc = tokenizer(read(SELECTION / "online768_v1.json")["provenance"])
    with RangeFile(cache, fetch) as pinned:
        raw_rows = source_rows(pinned)
    entries = read(SELECTION / "panel-windows.json")
    with (data / "online768_v1/train.bin").open("rb") as train:
        for name, entry in entries.items():
            panel = entry["panel"]
            for group in panel["panels"].values():
                for row in group:
                    offset = row["doc_offset"]
                    if "source_row" in row:
                        text = raw_rows[row["source_row"]]
                        if hashlib.sha256(text.encode()).hexdigest() != row["doc_id"]:
                            raise ValueError("Unexpected public source row")
                        ids = enc.encode_ordinary(text)
                        if len(ids) != row["source_doc_tokens"]:
                            raise ValueError("Unexpected public document length")
                        row["tokens"] = ids[offset:offset + 513]
                    else:
                        train.seek(2 * (row["source_doc_start"] + offset))
                        row["tokens"] = list(PACK.unpack(train.read(PACK.size)))
            payload = (json.dumps(panel, sort_keys=True, separators=(",", ":")) + "\n").encode()
            if hashlib.sha256(payload).hexdigest() != entry["digest"]:
                raise ValueError(f"Reconstructed panel differs from {name}")
            target = output / ("long768_v1/panels" if name.startswith("panel_") else "panels") / name
            target.parent.mkdir(parents=True, exist_ok=True)
            if target.exists():
                verify(target, entry["digest"])
            else:
                target.write_bytes(payload)
            print(f"Verified {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["streams", "panels"])
    parser.add_argument("--data", type=Path, default=DATA, help="Parent of the two packed datasets")
    parser.add_argument("--existing-long", type=Path, help="Optional verified local packed source for streams")
    parser.add_argument("--panel-output", type=Path, default=EXPERIMENT)
    parser.add_argument("--range-cache", type=Path, default=DEFAULT_CACHE)
    parser.add_argument("--offline", action="store_true", help="Read cached panel Parquet ranges only")
    args = parser.parse_args()
    if args.stage == "streams":
        prepare_streams(args.data, args.existing_long)
    else:
        prepare_panels(args.data, args.panel_output, args.range_cache, not args.offline)
