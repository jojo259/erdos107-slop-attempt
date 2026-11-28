"""Convert the archived supporting edges to counterclockwise vertex words."""

from itertools import combinations
import json
from pathlib import Path


DIRECTORY = Path(__file__).resolve().parent
ARCHIVE = (
    DIRECTORY.parents[1]
    / "heptagon_extensions"
    / "research_directions"
    / "centerpoint_triangles"
    / "nine_witnesses.json"
)


def positive_turn(a, b, c, rank):
    colors = sorted({v % 9 for v in (a, b, c)})
    parity = (b < a) + (c < b) + (c < a)
    if len(colors) == 3:
        middle = sorted(colors, key=rank.__getitem__)[1]
        positions = {3 * (v // 9) + colors.index(v % 9) for v in (a, b, c)}
        parity += any(
            p % 3 == colors.index(middle)
            and (p - 1) % 9 in positions
            and (p + 1) % 9 in positions
            for p in positions
        )
    return parity % 2 == 0


def cyclic_word(vertices, rank):
    successors = {}
    for a in vertices:
        b, = (
            b for b in vertices
            if b != a and all(
                positive_turn(a, b, c, rank) for c in vertices if c not in (a, b)
            )
        )
        successors[a] = b
    cycle = [min(vertices)]
    for _ in range(6):
        cycle.append(successors[cycle[-1]])
    assert set(cycle) == set(vertices) and successors[cycle[-1]] == cycle[0]
    assert all(positive_turn(a, b, c, rank) for a, b, c in combinations(cycle, 3))
    return cycle


def main():
    records = json.loads(ARCHIVE.read_text(encoding="ascii"))
    assert len(records) == 128
    rows = []
    for order, vertices in sorted(records.items()):
        assert len(order) == 9 and sorted(order) == list("012345678")
        assert len(vertices) == len(set(vertices)) == 7
        assert all(0 <= v < 27 for v in vertices)
        rank = {int(color): i for i, color in enumerate(order)}
        cycle = cyclic_word(vertices, rank)
        rows.append(" ".join([*order, *map(str, cycle)]))
    with (DIRECTORY / "nine-witnesses.txt").open("w", encoding="ascii", newline="\n") as output:
        output.write("\n".join(rows) + "\n")


if __name__ == "__main__":
    main()
