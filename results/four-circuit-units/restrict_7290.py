"""A restriction lower bound for the two-output order-3 plane unit.

An external OR joins the two designated outputs. Each deletion fixes one
necessary input to zero and simplifies at least one gate in the resulting
single-output circuit. A circuit consisting of one raw output is impossible
at these stages, as witnessed by the singleton incidence tables.
"""

from functools import cache
from itertools import combinations, product


def incident(p, l):
    return (p - l) % 13 in (0, 1, 3, 9)


def deletion_order(rows, cols):
    pool = [set(rows), set(cols)]
    full = [set(range(13)), set(range(13))]
    sequence = []
    while pool != full:
        for side, active in enumerate(pool):
            for vertex in sorted(full[side] - active):
                def edge(v, o):
                    return incident(v, o) if side == 0 else incident(o, v)
                witnesses = [(other, opposite) for other in active
                             for opposite in pool[1-side]
                             if edge(vertex, opposite) and not edge(other, opposite)]
                if witnesses:
                    active.add(vertex)
                    sequence.append((side, vertex, *witnesses[0]))
                    break
            else:
                continue
            break
        else:
            raise ValueError("No necessary vertex can be deleted")
    return list(reversed(sequence))


def bits(values):
    return sum(1 << i for i, value in enumerate(values) if value)


def table(rows, cols):
    def subsets(vertices):
        return list(combinations(vertices, 1)) + list(combinations(vertices, 2))
    cases = list(product(subsets(rows), subsets(cols)))
    target = bits(any(incident(p,l) for p in ps for l in ls) for ps, ls in cases)
    inputs = [bits(v in case[side] for case in cases)
              for side, vertices in enumerate((rows, cols)) for v in vertices]
    return inputs, target, len(cases)


def synthesis(inputs, target, count, budget):
    positives = [i for i in range(count) if target >> i & 1]
    negatives = [i for i in range(count) if not (target >> i & 1)]
    all_pairs = (1 << (len(positives)*len(negatives))) - 1

    @cache
    def separates(t):
        n = bits(not (t >> j & 1) for j in negatives)
        return sum(n << (k * len(negatives)) for k,i in enumerate(positives) if t >> i & 1)

    for omitted in inputs:
        missing = all_pairs
        for v in inputs:
            if v != omitted:
                missing &= ~separates(v)
        assert missing, "Every initial wire must be necessary for this search"

    @cache
    def search(state, left):
        if target in state:
            return ()
        if left < len(state)-1 or not left:
            return None
        slack = left - (len(state)-1)
        for i,j in combinations(range(len(state)), 2):
            a,b = state[i],state[j]
            others = state[:i]+state[i+1:j]+state[j+1:]
            missing = all_pairs
            for c in others:
                missing &= ~separates(c)
            for op,v in (('and',a&b), ('or',a|b)):
                if not v or v in state:
                    continue
                if v == target:
                    return ((op,a,b,v),)
                need = missing & ~separates(v)
                for saved in ((),(a,),(b,),(a,b)):
                    if len(saved) > slack:
                        continue
                    uncovered = need
                    for c in saved:
                        uncovered &= ~separates(c)
                    if uncovered:
                        continue
                    tail = search(tuple(sorted((*others, v, *saved))),left-1)
                    if tail is not None:
                        return ((op,a,b,v),) + tail
        return None

    answer = search(tuple(sorted(inputs)), budget)
    return answer, search.cache_info().misses


if __name__ == '__main__':
    rows = (0,1,2,3)
    cols = (0,1,2,12)
    deletions = deletion_order(rows, cols)
    inputs, target, count = table(rows, cols)
    print('Necessary input deletions:', len(deletions), flush=True)
    for budget in (10,11,12):
        witness, states = synthesis(inputs, target, count, budget)
        print(f'{budget} gates, {states} states, witness: {witness is not None}', flush=True)
        if witness is not None:
            assert len(witness) <= budget and witness[-1][-1] == target
            break
        print('Original two-output lower bound:', budget + len(deletions), flush=True)
