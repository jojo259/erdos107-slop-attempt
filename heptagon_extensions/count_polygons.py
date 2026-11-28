"""Count convex subsets by size in the available 32-point configurations."""

from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from exchange_78.central_directions.verify import seeds
from exchange_78.exchanges import det


def polygon_counts(points, orientation=det):
    # Lexicographic order equals horizontal order after an infinitesimal shear.
    points = sorted(points)
    n = len(points)
    counts = Counter()
    for left in range(n):
        ending = {}
        for right in range(left + 1, n):
            direct = (Counter({2: 1}), Counter({2: 1}))
            ending[left, right] = direct
            totals = [direct[0].copy(), direct[1].copy()]
            for middle in range(left + 1, right):
                chains = (Counter(), Counter())
                for previous in range(left, middle):
                    turn = orientation(points[previous], points[middle], points[right])
                    if not turn:
                        raise ValueError("Collinear triple in the input")
                    side = int(turn < 0)
                    for length, number in ending[previous, middle][side].items():
                        chains[side][length + 1] += number
                ending[middle, right] = chains
                for side in range(2):
                    totals[side].update(chains[side])
            # Any cup and cap with these endpoints have disjoint interiors
            # on opposite sides of the chord. Each polygon has one such pair.
            for lower, a in totals[0].items():
                for upper, b in totals[1].items():
                    size = lower + upper - 2
                    if size >= 3:
                        counts[size] += a * b
    return counts


if __name__ == "__main__":
    for name, points in seeds().items():
        counts = polygon_counts(points)
        print(f"{name} {dict(sorted(counts.items()))} total {sum(counts.values())}")
