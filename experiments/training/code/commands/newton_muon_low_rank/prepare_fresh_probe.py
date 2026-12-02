import hashlib
import json

def tokenizer_fingerprint(enc):
    h = hashlib.sha256()
    for token, rank in sorted(enc._mergeable_ranks.items(), key=lambda kv: kv[1]):
        h.update(rank.to_bytes(4, 'little')); h.update(len(token).to_bytes(4, 'little')); h.update(token)
    h.update(json.dumps(enc._special_tokens, sort_keys=True).encode()); h.update(enc._pat_str.encode())
    return h.hexdigest()
