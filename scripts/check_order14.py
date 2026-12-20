"""Exploratory counts for Order14, independent of the Lean proof."""
from collections import Counter
from check_order13 import trees13
from check_order25 import canonical, leaves


def trees14():
    trees = {canonical(t): t for tree in trees13() for v in range(13)
             for t in [tree + [(v, 13)]]}
    if len(trees) != 3159:
        raise ValueError(len(trees))
    return trees.values()


def check(trees, k):
    counts = Counter()
    for tree in trees:
        ls = leaves(tree)
        if len(ls) not in (4, 5):
            continue
        color = [0]
        for x, y in tree:
            assert y == len(color)
            color.append(1 - color[x])
        b, side_size = max((sum(color[v] == side for v in ls), color.count(side))
                           for side in (0, 1))
        p = 14 - side_size
        lo = (k * (k - 14 + b + 2) + (p - 1) * (13 - p - b) + 1) // 2
        hi = k * (12 - len(ls)) // 2
        if lo > hi:
            continue
        core = [i for i in range(14) if i not in ls]
        edges = [(core.index(i), core.index(j)) for i, j in tree if i in core and j in core]
        counts[len(ls), b, p, lo, hi, canonical(edges)] += 1
    for r in (4, 5):
        cases = {row: count for row, count in counts.items() if row[0] == r}
        print(f"k={k} leaves={r} trees={sum(cases.values())} "
              f"cores={len({row[-1] for row in cases})} "
              f"tree-density pairs={sum((row[4]-row[3]+1)*n for row, n in cases.items())}")


if __name__ == "__main__":
    trees = trees14()
    print("Trees by leaf count", dict(sorted(Counter(len(leaves(t)) for t in trees).items())))
    print("After numerical peeling, before the five-leaf argument")
    for k in range(14, 18):
        check(trees, k)
