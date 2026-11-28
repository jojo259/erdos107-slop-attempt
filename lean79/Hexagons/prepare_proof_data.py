"""Pack or restore the verified LRAT data using only the Python standard library."""

import argparse
from hashlib import sha256
import lzma
from pathlib import Path


DIRECTORY = Path(__file__).resolve().parent
WORK = DIRECTORY.parents[1] / ".es7-lean-deps" / "hexagon-work"
CERTIFICATES = {"projective": "hexagon16-lean.lrat", "corners": "corners16-lean.lrat"}
BLOCK_SIZE = 1 << 20


def transfer(source, target):
    digest = sha256()
    size = 0
    while block := source.read(BLOCK_SIZE):
        digest.update(block)
        target.write(block)
        size += len(block)
    return digest.hexdigest(), size


def pack(raw, packed, manifest):
    temporary = packed.with_name(packed.name + ".tmp")
    with raw.open("rb") as source, lzma.open(temporary, "wb", preset=3) as target:
        digest, size = transfer(source, target)
    temporary.replace(packed)
    manifest.write_text(f"{digest} {size}\n", encoding="ascii", newline="\n")
    print(f"{size:,} LRAT bytes packed into {packed.stat().st_size:,} bytes")


def restore(raw, packed, manifest):
    expected_hash, recorded_size = manifest.read_text(encoding="ascii").split()
    expected_size = int(recorded_size)
    if raw.is_file() and raw.stat().st_size == expected_size:
        with raw.open("rb") as source:
            digest = sha256()
            while block := source.read(BLOCK_SIZE):
                digest.update(block)
        if digest.hexdigest() == expected_hash:
            print(f"Verified existing {raw.name} ({expected_size:,} bytes)")
            return
    raw.parent.mkdir(parents=True, exist_ok=True)
    temporary = raw.with_name(raw.name + ".tmp")
    with lzma.open(packed, "rb") as source, temporary.open("wb") as target:
        digest, size = transfer(source, target)
    if (digest, size) != (expected_hash, expected_size):
        temporary.unlink()
        raise ValueError(f"Restored proof did not match {manifest.name}")
    temporary.replace(raw)
    print(f"Restored {raw.name} ({size:,} verified bytes)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=tuple(CERTIFICATES))
    parser.add_argument("--pack", action="store_true")
    options = parser.parse_args()
    name = CERTIFICATES[options.case]
    raw = WORK / name
    packed = DIRECTORY / "generated" / (name + ".xz")
    manifest = packed.with_name(name + ".sha256")
    operation = pack if options.pack else restore
    operation(raw, packed, manifest)
