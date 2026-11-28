"""Check exact geometric witnesses and orientation constraints for available 32-point sets."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from exchange_78.balanced_words.verify import mirror
from exchange_78.exchanges import EXTREMAL_ARCHIVE, Order
from hull_edge_splits.verify import outgoing_labels, require

LOCAL_SEEDS = (ROOT / "triangular_groups/sharp_32.xy",
               ROOT / "polygon_partitions/line_obstruction_32.xy")
ARCHIVED_SEEDS = ("joint25", "no_pivot")
SEED_ARCHIVE = EXTREMAL_ARCHIVE


def available_seed_names():
    loose = tuple(path.stem for path in LOCAL_SEEDS if path.is_file())
    return loose + (ARCHIVED_SEEDS if SEED_ARCHIVE.is_file() else ())


def seeds(names=None):
    names = set(available_seed_names() if names is None else names)
    result = {}
    for path in LOCAL_SEEDS:
        if path.stem in names:
            result[path.stem] = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    requested_archive = tuple(key for key in ARCHIVED_SEEDS if key in names)
    if requested_archive:
        with ZipFile(SEED_ARCHIVE) as archive:
            for key in requested_archive:
                result[key] = json.loads(archive.read("witnesses/" + key + ".json"))["points"]
    return result


# Input labels are zero-based in the original coordinate file.
AFFINE = {
    "sharp_32": (7, 1075, (5, 17, 26), 14),
    "line_obstruction_32": (-371, 129, (0, 30), 18),
    "joint25": (-2000, 7, (15, 17), 18),
    "no_pivot": (-640, 11, (1, 2, 3, 6, 22, 26, 27, 28), 18),
}


def check_points(points, expected):
    require(all(a[0] < b[0] for a, b in zip(points, points[1:])), "Horizontal tie")
    require(Order(points).capacities() == (5, 5, 6), "Incorrect cup, cap or polygon maximum")
    outgoing = outgoing_labels(points)
    incoming = outgoing_labels(mirror(points))[::-1]
    centers = [i for i, (o, g) in enumerate(zip(outgoing, incoming)) if (2, 2) in o and (2, 2) in g]
    require(len(centers) == expected, "Incorrect central count")
    return centers


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    affine_script = HERE / "affine.cjs"
    projective_script = HERE / "projective.cjs"
    if affine_script.is_file():
        parser.add_argument("--affine", action="store_true", help="also prove all four affine upper bounds")
    if projective_script.is_file():
        parser.add_argument("--projective", type=int, metavar="TARGET",
                            help="exclude this central count over subset-preserving projective charts")
    args = parser.parse_args()
    examples = seeds()
    for name, pts in examples.items():
        a, b, omit, number = AFFINE[name]
        require(len(pts) == 32 and Order(sorted(pts)).capacities()[2] == 6,
                "Source fails the convexity check")
        transformed = sorted((a*x+b*y, -b*x+a*y) for i, (x, y) in enumerate(pts) if i not in omit)
        positions = check_points(transformed, number)
        print(f"{name}: {number} central points among {len(transformed)} survivors;"
              f" indices in transformed order {positions}.", flush=True)
    chart = []
    for i, (x, y) in enumerate(examples["sharp_32"]):
        if i in (14, 31):
            continue
        u, v = 3*x + 1172, 3*y - 7170
        h = 7*u + v
        require(h > 0, "Projective denominator sign")
        chart.append((Fraction(-u + 7*v, h), Fraction(1, h)))
    check_points(sorted(chart), 18)
    print("Verified the rational sharp_32 projective chart with 18 central points.", flush=True)
    if getattr(args, "affine", False):
        subprocess.run(["node", str(affine_script)], input=json.dumps(examples),
                       text=True, check=True)
    projective_target = getattr(args, "projective", None)
    if projective_target is not None:
        subprocess.run(["node", str(projective_script), str(projective_target)],
                       input=json.dumps(examples), text=True, check=True)
