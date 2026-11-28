"""Extract the geometric premises used by an archived moving-core RUP proof."""

from argparse import ArgumentParser
from gzip import open as gzip_open
from itertools import combinations
from json import load
from pathlib import Path

from exchange_78.exchanges import det
from heptagon_extensions.core_exchanges.moving_core import Extension
from heptagon_extensions.global_chains import replay


ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / "heptagon_extensions" / "core_exchanges"
CASES = {
    "five_layers": "tree_five_hex_core_drop_29.json.gz",
    "unique": "tree_unique4_00_16_17_32.json.gz",
}


def write_rows(path, rows):
    with path.open("w", encoding="ascii", newline="\n") as handle:
        for row in rows:
            handle.write(" ".join(map(str, row)) + "\n")


def export(case):
    with gzip_open(ARCHIVE / CASES[case], "rt") as handle:
        archive = load(handle)
    points = [tuple(map(int, point)) for point in archive["case"]["points"]]
    assert len(points) == 29 and archive["status"] == 2
    proof = archive["proof"]
    live = {hint for _, hints in proof for hint in hints}
    tags = {0: (0,)}
    meanings = {1: (0,)}

    def keep_reason(index, reason):
        if index in live:
            tags[index] = reason

    def assign_meaning(index, factors):
        negated = False
        free = []
        for triple in factors:
            negated ^= (sum(a > b for a, b in combinations(triple, 2)) % 2 == 1)
            a, b, c = sorted(triple)
            if c < len(points):
                negated ^= det(points[a], points[b], points[c]) < 0
            else:
                free.extend((a, b, c))
        meanings[index] = (int(negated), *free)

    formula = Extension(points, 4, on_clause=keep_reason, on_variable=assign_meaning)
    input_count = len(formula.clauses)
    selected = sorted(index for index in live if index < input_count)
    base = [formula.clauses[index] for index in selected]
    assert all(index in tags for index in selected)
    replay(formula.clauses, formula.variables, proof)

    variables = sorted({abs(lit) for row in base for lit in row} |
                       {abs(lit) for row, _ in proof for lit in row})
    renumber = {old: index for index, old in enumerate(variables, 1)}

    def converted(row):
        return [renumber[abs(lit)] * (1 if lit > 0 else -1) for lit in row]

    row_ids = {old: index for index, old in enumerate(selected, 1)}
    row_ids.update((input_count + index, len(base) + index + 1)
                   for index in range(len(proof)))
    output = Path(__file__).parent / "generated"
    output.mkdir(exist_ok=True)
    write_rows(output / f"{case}.xy", points)
    write_rows(output / f"{case}.atoms", (meanings[item] for item in variables))
    write_rows(output / f"{case}.premises",
               ((*tags[index], *converted(row)) for index, row in zip(selected, base)))
    write_rows(output / f"{case}.lrat",
               ((len(base) + i + 1, *converted(row), 0,
                 *(row_ids[hint] for hint in hints), 0)
                for i, (row, hints) in enumerate(proof)))
    if case == "five_layers":
        source = ROOT / "triangular_groups" / "sharp_32.xy"
        sharp = [tuple(map(int, row.split())) for row in source.read_text().splitlines()]
        assert len(sharp) == 32 and set(points) <= set(sharp)
        write_rows(output / "five_layers_extended.xy", points + [point for point in sharp if point not in points])
    print(f"{case}: {formula.variables} original variables, {input_count} input clauses, "
          f"{len(base)} used inputs, {len(variables)} used variables, {len(proof)} RUP steps")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=CASES)
    export(parser.parse_args().case)
