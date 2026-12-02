"""Extend the registered step-192 document draw by one disjoint 104-document panel."""
import argparse
import hashlib
from pathlib import Path

from panels import (COUNTS, DESTINATION, LENGTH, PACK, PARENT, SEEDS, SOURCE,
                    build, excluded_ids, read_json, records, sha)


THIRD_SEED = 20261123
ALL_SEEDS = (*SEEDS, THIRD_SEED)
ORIGINAL_DIGESTS = {
    20261121: "5446ae8f58959625379d430eca704151b0ae719aad5528aa9a36450c2aa363eb",
    20261122: "c2789a2c1fe10d73c4eeb5c2a16be602a0607b734d40e151d78073b726664667",
}


def verify_windows(output):
    """Cross-check every packed example against the independently indexed source bytes."""
    seen_ids, seen_windows, offsets = set(), set(), {}
    excluded, _ = excluded_ids()
    with (SOURCE / "train.bin").open("rb") as source, (PARENT / "train.bin").open("rb") as parent:
        prefix_bytes = 0
        while chunk := parent.read(4 << 20):
            if source.read(len(chunk)) != chunk:
                raise ValueError("step-192 training prefix differs from the candidate stream")
            prefix_bytes += len(chunk)
        for seed in ALL_SEEDS:
            panel = read_json(output / f"seed_{seed}.json")
            if panel["seed"] != seed or panel["sequence_length"] != LENGTH or set(panel["panels"]) != set(COUNTS):
                raise ValueError("unexpected panel structure")
            for role, count in COUNTS.items():
                rows = panel["panels"][role]
                if len(rows) != count:
                    raise ValueError(f"wrong number of {role} documents")
                for row in rows:
                    doc = row["doc_id"]
                    start, offset, size = row["source_doc_start"], row["doc_offset"], row["source_doc_tokens"]
                    if 2 * start < prefix_bytes or not (0 < offset and offset + LENGTH + 1 < size):
                        raise ValueError(f"window outside the allowed document interior: {doc}")
                    source.seek(2 * (start + offset))
                    window = source.read(PACK.size)
                    if window != PACK.pack(*row["tokens"]):
                        raise ValueError(f"source tokens disagree: {doc}")
                    sig = hashlib.sha256(window).digest()
                    if doc in seen_ids or doc in excluded or sig in seen_windows or start in offsets:
                        raise ValueError(f"document or window overlap: {doc}")
                    seen_ids.add(doc)
                    seen_windows.add(sig)
                    offsets[start] = (doc, size)
    for record in records(SOURCE / "documents.jsonl"):
        if record["partition"] != "train":
            if record["document_sha256"] in seen_ids:
                raise ValueError("panel overlaps a historical evaluation partition")
            continue
        start = record["start"]
        if start in offsets and offsets.pop(start) != (record["document_sha256"], record["tokens"]):
            raise ValueError(f"indexed document disagrees at {start}")
    if offsets or len(seen_ids) != len(ALL_SEEDS) * sum(COUNTS.values()):
        raise ValueError("incomplete source-index verification")
    print(f"Verified {len(seen_ids)} document identities, {len(seen_windows)} windows, "
          f"{prefix_bytes} training-prefix bytes, and all historical exclusions.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DESTINATION)
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    audit = read_json(args.output / "audit.json")
    for seed, digest in ORIGINAL_DIGESTS.items():
        name = f"seed_{seed}.json"
        if digest != audit["panel_file_sha256"][name] or digest != sha(args.output / name):
            raise ValueError(f"original registered panel is missing or changed: {name}")
    build(args.output, args.verify_only, seeds=ALL_SEEDS, audit_name="audit_three_seeds.json")
    verify_windows(args.output)
