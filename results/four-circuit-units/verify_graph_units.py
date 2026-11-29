"""Reproduce the lower bounds and verify the witnesses for three desk units.

Run with Python 3 from this directory or specify the path to this file.
The companion restrict_7290.py provides the live-wire enumeration.
"""

from itertools import product
from restrict_7290 import bits, synthesis


UNITS = [
    ("L-meta-54300", 810682, [('col',5),('col',4),('row',1)], [
        ('or',0,1), ('or',10,4), ('or',2,5), ('or',11,12), ('or',11,6),
        ('or',12,7), ('and',13,3), ('or',15,8), ('or',17,9), ('and',14,18),
        ('or',19,16)]),
    ("L-meta-53696", 275446, [('col',5)], [
        ('or',5,6), ('or',8,9), ('or',10,11), ('and',0,12), ('or',4,5),
        ('or',6,7), ('or',14,15), ('and',1,16), ('and',2,14), ('and',3,4),
        ('or',13,17), ('or',18,19), ('or',20,21)]),
    ("L-meta-54301", 810687, [('col',5),('col',4),('row',0)], [
        ('or',7,8), ('or',10,9), ('or',1,4), ('or',2,5), ('or',12,13),
        ('or',12,6), ('or',13,11), ('and',14,3), ('and',15,16),
        ('or',18,17), ('or',19,0)]),
]


def verify(name, mask, deletions, circuit):
    def edge(p,l):
        return bool(mask >> (6*p+l) & 1)

    rows,cols = list(range(4)),list(range(6))
    for p,l in product(rows,cols):
        wires = [p==i for i in rows] + [l==j for j in cols]
        for op,x,y in circuit:
            assert 0 <= x < len(wires) and 0 <= y < len(wires)
            assert op in ('and','or')
            wires.append(wires[x] and wires[y] if op=='and' else wires[x] or wires[y])
        assert wires[-1] == edge(p,l)

    # The witness cells force use of the specified input. Setting it to zero
    # removes its first consuming gate (false AND a = false, false OR a = a).
    # The restricted target is nonconstant and cannot be a raw input wire.
    for side,v in deletions:
        if side == 'row':
            assert any(edge(v,l) and not edge(p,l) for p in rows for l in cols)
            rows.remove(v)
        else:
            assert any(edge(p,v) and not edge(p,l) for p in rows for l in cols)
            cols.remove(v)
        cells = list(product(rows,cols))
        input_tables = [bits(pair[s]==k for pair in cells)
                        for s,vertices in enumerate((rows,cols)) for k in vertices]
        goal = bits(edge(p,l) for p,l in cells)
        assert goal not in [0, (1 << len(cells))-1, *input_tables]

    reduced_budget = len(circuit) - 1 - len(deletions)
    witness, states = synthesis(input_tables,goal,len(cells),reduced_budget)
    assert witness is None
    print(f'{name}: minimum {len(circuit)}. Witness verified on all 24 inputs; '
          f'{states:,} reduced search states checked.', flush=True)


if __name__ == '__main__':
    for unit in UNITS:
        verify(*unit)
