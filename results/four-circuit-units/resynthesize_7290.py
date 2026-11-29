"""Search three-gate parts of the tight star constructions for two-gate replacements."""

from itertools import combinations, combinations_with_replacement
from check_7290 import INPUTS, SUBSETS, instance, star_circuit, wire_values


def windows(wire, gates):
    first = gates[wire - INPUTS][1:]
    for child in first:
        if child < INPUTS:
            continue
        for other in (*first, *gates[child - INPUTS][1:]):
            if other >= INPUTS and other != child:
                yield frozenset((wire, child, other))


def two_gates(sources, values, visible, desired):
    # On the downstream care set, (s op t) AND u must contain every true
    # bit in the target in both operands, and similarly for OR on false bits.
    distinct = {values[i] & visible: i for i in sources}
    yes = {t:i for t,i in distinct.items() if t & desired == desired}
    no = {t:i for t,i in distinct.items() if t & ~desired == 0}
    for (p, i), (q, j) in combinations_with_replacement(distinct.items(), 2):
        for op, start in (('or', p|q), ('and', p&q)):
            if start & desired == desired:
                for t, k in yes.items():
                    if start & t == desired:
                        return (op,i,j), ('and',k)
            if start & ~desired == 0:
                for t, k in no.items():
                    if start | t == desired:
                        return (op,i,j), ('or',k)
    return None


if __name__ == '__main__':
    inputs, expected, positive_edges = instance()
    universe = (1 << len(SUBSETS)**2) - 1
    checked = 0
    for seed in range(24):
        gates, (a,b) = star_circuit(seed,seed%2)
        values = wire_values(inputs,gates)
        assert values[a] | values[b] == expected
        assert positive_edges & values[a] & ~values[b]
        assert positive_edges & values[b] & ~values[a]
        care = {a: universe ^ values[b], b: universe ^ values[a]}
        for idx in reversed(range(len(gates))):
            wire = INPUTS + idx
            op,left,right = gates[idx]
            visible = care[wire]
            desired = values[wire] & visible
            for window in set(windows(wire,gates)):
                # Each internal wire has a single consumer. All earlier
                # wires outside the window can still be used at its root.
                sources = [x for x in range(wire) if x not in window]
                checked += 1
                replacement = two_gates(sources,values,visible,desired)
                if replacement:
                    raise SystemExit(f'Candidate: {seed}, {wire}, {window}, {replacement}')
            for p,q in ((left,right),(right,left)):
                if p >= INPUTS:
                    care[p] = visible & (values[q] if op=='and' else universe ^ values[q])
    print(f'No two-gate replacement in {checked} three-gate windows.')
