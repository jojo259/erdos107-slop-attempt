"""Prepare the sixteen-point hexagon calculation and its premise map."""

import argparse
from itertools import combinations
from pathlib import Path

from heptagon_extensions.global_chains import formula


def variable_row(key):
    if isinstance(key[0], int):
        return (0, *key)
    if key[0] == "along":
        _, a, i, j, length, sign = key
        return (1, int(sign > 0), a, i, j, length)
    if key[0] == "between":
        _, a, j, length, sign = key
        return (2, int(sign > 0), a, j, length)
    raise ValueError(f"Unrecognized symbol {key}")


def path_predecessor(symbol):
    if symbol[0] == 0:
        _, a, i, j = symbol
        return a, i, j, 3
    if symbol[0] == 1:
        _, _, a, i, j, length = symbol
        return a, i, j, length
    raise ValueError(f"Expected an ordered path, got {symbol}")


def premise_row(row, symbols):
    words = [symbols[abs(lit)] for lit in row]
    kinds = tuple(word[0] for word in words)
    if kinds == (0, 0, 0):
        triples = [word[1:] for word in words]
        labels = sorted({x for t in triples for x in t})
        if len(labels) != 4:
            raise ValueError(f"Expected four labels in a sign premise, got {row}")
        packet = list(combinations(labels, 3))
        return (0, *labels, *(packet.index(t) for t in triples), int(row[1] > 0))
    if len(words) == 2 and kinds[1] == 2 and row[1] > 0:
        _, color, start, end, length = words[1]
        a, i, j, old_length = path_predecessor(words[0])
        if (a, j, old_length) != (start, end, length):
            raise ValueError(f"Unexpected path and span relation {row}")
        return (1, color, a, i, j, length)
    if len(words) == 2 and kinds[1] == 0:
        a, i, j, length = path_predecessor(words[0])
        _, u, v, b = words[1]
        if (u, v) != (i, j):
            raise ValueError(f"Unexpected final turn {row}")
        return (2, int(row[1] < 0), a, i, j, length, b)
    if len(words) == 3 and kinds[1:] == (0, 1):
        _, color, a, j, b, length = words[2]
        before, i, previous, old_length = path_predecessor(words[0])
        if (before, previous, old_length, (0, i, j, b)) != (a, j, length - 1, words[1]):
            raise ValueError(f"Unexpected path extension {row}")
        return (3, color, a, i, j, old_length, b)
    if kinds == (2, 2):
        _, positive, a, b, cup = words[0]
        _, negative, start, end, cap = words[1]
        if (positive, negative, start, end) != (1, 0, a, b):
            raise ValueError(f"Unexpected cup-cap pair {row}")
        return (4, a, b, cup, cap)
    raise ValueError(f"Unrecognized clause {row}")


def write_rows(path, rows):
    with path.open("w", encoding="ascii", newline="\n") as target:
        for row in rows:
            target.write(" ".join(map(str, row)) + "\n")


def problem(case):
    cap_limit = 4 if case == "projective" else 5
    count, clauses, variables = formula(16, 5, cap_limit, target=6, with_variables=True)
    symbols = {i: variable_row(key) for key, i in variables.items()}
    rules = [premise_row(row, symbols) for row in clauses]
    if case == "corners":
        for i in range(1, 15):
            clauses.append([-variables[0, i, 15]])
            rules.append((5, i))
        for key, variable in variables.items():
            if key[0] == "between" and key[3:] == (5, -1):
                _, a, b, _, _ = key
                if (a, b) == (0, 15):
                    clauses.append([variable])
                    rules.append((6,))
                else:
                    clauses.append([-variable])
                    rules.append((7, a, b))
    return count, clauses, symbols, rules


def prepare(output, case):
    count, clauses, symbols, rules = problem(case)
    prefix = "sixteen" if case == "projective" else "corners"
    output.mkdir(parents=True, exist_ok=True)
    write_rows(output / f"{prefix}.clauses", clauses)
    write_rows(output / f"{prefix}.variables", (symbols[i] for i in range(1, count + 1)))
    write_rows(output / f"{prefix}.rules", rules)
    print(f"{count:,} variables and {len(clauses):,} interpreted premises")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=("projective", "corners"), default="projective")
    parser.add_argument(
        "--output", type=Path, default=Path(__file__).resolve().parent / "generated"
    )
    args = parser.parse_args()
    prepare(args.output, args.case)
