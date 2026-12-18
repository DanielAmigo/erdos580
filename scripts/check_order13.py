"""Exploratory enumeration for Order13. Independent of the Lean proof."""
from collections import Counter
from check_order25 import canonical, leaves


def trees13():
    trees = {"()": []}
    for n in range(2, 14):
        # Every tree can be built by adding a leaf to a smaller tree.
        trees = {canonical(t): t for tree in trees.values() for v in range(n - 1)
                 for t in [tree + [(v, n - 1)]]}
    if len(trees) != 1301:
        raise ValueError(len(trees))
    return trees.values()


def check(trees, k):
    counts = Counter()
    short = 0
    for t in trees:
        ls = leaves(t)
        if not 3 <= len(ls) <= 5:
            continue
        color = [0]
        for i, j in t:
            color.append(1 - color[i])
        bounds = []
        for side in [0, 1]:
            b = sum(color[v] == side for v in ls)
            p = color.count(1 - side)
            bounds.append(k * (k - 13 + b + 2) + (p - 1) * (12 - p - b))
        f = 13 - len(ls)
        e = (max(bounds) + 1) // 2
        if 2 * e > k * (f - 2):
            continue
        deg = Counter(v for edge in t for v in edge)
        if len(ls) == 3 and any({deg[i], deg[j]} == {1, 3} for i, j in t):
            short += 1
            continue
        vs = [v for v in range(13) if v not in ls]
        core = [(vs.index(i), vs.index(j)) for i, j in t if i in vs and j in vs]
        counts[f, e, canonical(core)] += 1
    print(k, sum(counts.values()) + short, short, sum(counts.values()), len(counts))
    return sum(counts.values()), len(counts)


if __name__ == "__main__":
    trees = trees13()
    print("k  numerical  short-arm  remaining  core/bound")
    for k in range(13, 16):
        check(trees, k)
