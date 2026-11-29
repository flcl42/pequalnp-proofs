"""Cross-check the gate bound for the reduced L-meta-54301 instance with CaDiCaL."""

import argparse
import gzip
from itertools import combinations, product
from pathlib import Path
from shutil import which
from subprocess import run


MASK = 810687
REMOVED_ROWS = (0,)
REMOVED_COLUMNS = (5, 4)
RETAINED_ROWS = (1, 2, 3)
RETAINED_COLUMNS = (0, 1, 2, 3)


def adjacency(row, column):
    return (MASK >> (6 * row + column)) & 1


def check_reduction():
    # Each deletion makes a necessary input zero, so a gate using it simplifies.
    # A positive and a negative cell certify necessity after each earlier deletion.
    rows = set(range(4))
    columns = set(range(6))
    for column in REMOVED_COLUMNS:
        assert column in columns and {0, column} <= columns and 1 in rows
        assert adjacency(1, column) and not adjacency(1, 0)
        columns.remove(column)
    for row in REMOVED_ROWS:
        assert row in rows and {1, row} <= rows and 0 in columns
        assert adjacency(row, 0) and not adjacency(1, 0)
        rows.remove(row)
    assert tuple(sorted(rows)) == RETAINED_ROWS
    assert tuple(sorted(columns)) == RETAINED_COLUMNS


def dimacs(bound):
    cells = list(product(RETAINED_ROWS, RETAINED_COLUMNS))
    input_count = len(RETAINED_ROWS) + len(RETAINED_COLUMNS)
    next_variable = 0
    clauses = []

    def variable():
        nonlocal next_variable
        next_variable += 1
        return next_variable

    def choose_one(selectors):
        clauses.append(selectors)
        clauses.extend([-a, -b] for a, b in combinations(selectors, 2))

    values = [[variable() for _ in cells] for _ in range(input_count + bound)]
    for cell, (row, column) in enumerate(cells):
        active = {
            RETAINED_ROWS.index(row),
            len(RETAINED_ROWS) + RETAINED_COLUMNS.index(column),
        }
        for wire in range(input_count):
            value = values[wire][cell]
            clauses.append([value if wire in active else -value])
        output = values[-1][cell]
        clauses.append([output if adjacency(row, column) else -output])

    for gate in range(input_count, input_count + bound):
        left = [variable() for _ in range(gate)]
        right = [variable() for _ in range(gate)]
        is_or = variable()
        choose_one(left)
        choose_one(right)
        # AND and OR commute, so their left wire index can be at most the right index.
        # Equality permits padding a shorter circuit by copying its output.
        clauses.extend([-left[b], -right[a]] for a, b in combinations(range(gate), 2))

        for cell, z in enumerate(values[gate]):
            x, y = variable(), variable()
            for wire in range(gate):
                value = values[wire][cell]
                l, r = left[wire], right[wire]
                clauses.extend(([-l, -value, x], [-l, value, -x],
                                [-r, -value, y], [-r, value, -y]))
            clauses.extend(([-is_or, -x, z], [-is_or, -y, z], [-is_or, x, y, -z],
                            [is_or, x, -z], [is_or, y, -z], [is_or, -x, -y, z]))

    body = "".join(" ".join(map(str, clause)) + " 0\n" for clause in clauses)
    return f"p cnf {next_variable} {len(clauses)}\n" + body


def check_rup_certificate(formula, path):
    source_clauses = formula.splitlines()[1:]
    clauses = {i: frozenset(map(int, line.split()[:-1]))
               for i, line in enumerate(source_clauses, 1)}
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="ascii") as proof:
        for line in proof:
            index, *tokens = line.split()
            if tokens[0] == "d":
                for removed in map(int, tokens[1:-1]):
                    clauses.pop(removed)
                continue

            split = tokens.index("0")
            clause = frozenset(map(int, tokens[:split]))
            true_literals = {-literal for literal in clause}
            contradiction = bool(true_literals & clause)
            for hint in map(int, tokens[split + 1:-1]):
                if contradiction:
                    break
                if hint <= 0:
                    raise ValueError("This checker supports only RUP additions")
                hinted = clauses[hint]
                if not hinted.isdisjoint(true_literals):
                    raise ValueError(f"Satisfied hint {hint} at addition {index}")
                undecided = [literal for literal in hinted if -literal not in true_literals]
                if len(undecided) > 1:
                    raise ValueError(f"Nonunit hint {hint} at addition {index}")
                if undecided:
                    true_literals.add(undecided[0])
                else:
                    contradiction = True
            if not contradiction:
                raise ValueError(f"No conflict at addition {index}")
            if not clause:
                return
            if int(index) in clauses:
                raise ValueError(f"Clause index {index} is already in use")
            clauses[int(index)] = clause
    raise ValueError("The certificate did not derive the empty clause")


def main():
    pinned_solver = (Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0"
                     / "bin/cadical.exe")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", default=which("cadical") or str(pinned_solver))
    parser.add_argument("--artifacts", type=Path,
                        help="directory for the seven-gate CNF and its text LRAT proof")
    parser.add_argument("--verify", type=Path,
                        help="replay an existing text LRAT proof without invoking CaDiCaL")
    args = parser.parse_args()
    check_reduction()
    if args.verify is not None:
        check_rup_certificate(dimacs(7), args.verify)
        print("Verified the empty clause by RUP")
        return

    for bound, expected_code in ((7, 20), (8, 10)):
        formula = dimacs(bound)
        print(f"Reduced bound {bound}: {formula.splitlines()[0]}", flush=True)
        command = [args.solver, "-q"]
        if args.artifacts is not None and bound == 7:
            args.artifacts.mkdir(parents=True, exist_ok=True)
            cnf = args.artifacts / "54301-reduced-7.cnf"
            lrat = args.artifacts / "54301-reduced-7.lrat"
            cnf.write_text(formula, encoding="ascii")
            command.extend(("--lrat", "--no-binary", "--checkproof=3", str(cnf), str(lrat)))
            result = run(command, capture_output=True, text=True)
        else:
            result = run(command, input=formula, capture_output=True, text=True)
        if result.returncode != expected_code:
            raise SystemExit(f"Unexpected result {result.returncode}\n{result.stdout}{result.stderr}")
        print(next(line for line in result.stdout.splitlines() if line.startswith("s ")))


if __name__ == "__main__":
    main()
