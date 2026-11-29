"""Check the 63-gate construction for L-meta-7290 and search local replacements.

Each promised input is an unordered nonempty set of at most two points and
one of at most two lines. Repeated indices in Lean correspond to singleton
sets. The last OR is external to the circuit, as in the posted statement.
"""

from itertools import combinations
from random import Random


DIFFERENCES = {0, 1, 3, 9}
SIZE = 13
INPUTS = 2 * SIZE
SUBSETS = [(i,) for i in range(SIZE)] + list(combinations(range(SIZE), 2))


def incident(point, line):
    return (point - line) % SIZE in DIFFERENCES


def instance():
    cases = [(p, l) for p in SUBSETS for l in SUBSETS]
    expected = sum(1 << k for k, (p, l) in enumerate(cases)
                   if any(incident(x, y) for x in p for y in l))
    wires = [
        sum(1 << k for k, case in enumerate(cases) if i in case[side])
        for side in range(2) for i in range(SIZE)
    ]
    edges = sum(1 << k for k, (p, l) in enumerate(cases)
                if len(p) == len(l) == 1 and incident(p[0], l[0]))
    return wires, expected, edges


def star_circuit(seed, dual):
    rng = Random(seed)
    gates = []

    def gate(op, a, b):
        gates.append((op, a, b))
        return INPUTS + len(gates) - 1

    def join(terms):
        terms = list(terms)
        while len(terms) > 1:
            a = terms.pop(rng.randrange(len(terms)))
            b = terms.pop(rng.randrange(len(terms)))
            terms.append(gate('or', a, b))
        return terms[0]

    stars = []
    order = list(range(SIZE))
    rng.shuffle(order)
    for i in order:
        if dual:
            neighbors = [j for j in range(SIZE) if incident(j, i)]
            stars.append(gate('and', SIZE + i, join(neighbors)))
        else:
            neighbors = [SIZE + j for j in range(SIZE) if incident(i, j)]
            stars.append(gate('and', i, join(neighbors)))
    division = rng.randrange(1, SIZE)
    return gates, (join(stars[:division]), join(stars[division:]))


def wire_values(inputs, gates):
    values = inputs[:]
    for op, a, b in gates:
        values.append(values[a] & values[b] if op == 'and' else values[a] | values[b])
    return values


def search(gates, outputs, inputs, expected, edges, universe):
    values = wire_values(inputs, gates)
    a, b = outputs
    assert len(gates) == 63 and values[a] | values[b] == expected
    assert edges & values[a] & ~values[b] and edges & values[b] & ~values[a]

    # A single-use gate has one path to the output. It matters only where
    # every other operand on that path makes its value observable.
    care = {a: universe ^ values[b], b: universe ^ values[a]}
    stats = [0, 0]
    for index in reversed(range(len(gates))):
        wire = INPUTS + index
        op, x, y = gates[index]
        visible = care[wire]
        desired = visible & values[wire]
        for replacement in range(wire):
            stats[0] += 1
            if visible & values[replacement] == desired:
                return stats, (wire, replacement)
        # Try replacing a gate plus one of its children by a single gate fed
        # by two wires already available before the child. The child's sole
        # consumer is then gone. Also allow the other operand of the parent.
        for child, sibling in ((x, y), (y, x)):
            if child < INPUTS:
                continue
            sources = list(range(child))
            if sibling not in sources:
                sources.append(sibling)
            for p, q in combinations(sources, 2):
                vp, vq = values[p], values[q]
                stats[1] += 2
                if visible & vp & vq == desired:
                    return stats, (wire, child, 'and', p, q)
                if visible & (vp | vq) == desired:
                    return stats, (wire, child, 'or', p, q)
        for operand, other in ((x, y), (y, x)):
            if operand >= INPUTS:
                assert operand not in care
                care[operand] = visible & (values[other] if op == 'and'
                                           else universe ^ values[other])
    return stats, None


if __name__ == '__main__':
    neighborhoods = [{j for j in range(SIZE) if incident(i,j)} for i in range(SIZE)]
    assert sum(map(len, neighborhoods)) == 52
    assert all(len(a & b) == 1 for a,b in combinations(neighborhoods, 2))
    assert all(i in neighbors for i,neighbors in enumerate(neighborhoods))
    # A true rectangle is a star, since two rows have only one common line.
    # Each one covers at most one diagonal matching edge, so at least 13 are
    # needed. With separately built stars and two OR outputs, e incidences in
    # a star cost e gates, with k-2 more gates to join k stars.
    assert 52 + SIZE - 2 == 63
    data, expected, edges = instance()
    universe = (1 << len(SUBSETS) ** 2) - 1
    totals = [0, 0]
    for k in range(12):
        gates, outputs = star_circuit(k, k % 2)
        stats, candidate = search(gates, outputs, data, expected, edges, universe)
        if candidate:
            raise SystemExit(f'Candidate for verification in circuit {k}: {candidate}')
        totals = [x + y for x, y in zip(totals, stats)]
    print(f'12 circuits with 63 counted gates verified on all {len(SUBSETS)**2} unique inputs.')
    print(f'{totals[0]} wire substitutions and {totals[1]} two-gate compressions checked.')
