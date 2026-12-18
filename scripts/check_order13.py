"""Exploratory enumeration for Order13. Independent of the Lean proof."""
import ast
import re
from collections import Counter
from pathlib import Path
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


def arms(tree, degree):
    """Distances from the unique branching vertex in a three-leaf tree."""
    center, = [v for v, d in degree.items() if d == 3]
    adj = [[] for _ in degree]
    for i, j in tree:
        adj[i].append(j)
        adj[j].append(i)
    lengths = []
    for v in adj[center]:
        previous, length = center, 1
        while degree[v] == 2:
            w, = [u for u in adj[v] if u != previous]
            previous, v, length = v, w, length + 1
        lengths.append(length)
    return tuple(sorted(lengths))


def verified_patterns(more=False):
    """Read the actual pattern definitions in the Lean modules."""
    folder = Path(__file__).resolve().parents[1] / "Erdos580"
    source = (folder / "Order28Data.lean").read_text(encoding="utf-8")
    source += (folder / "Order28Extra.lean").read_text(encoding="utf-8")
    if more:
        source += (folder / "Order26More.lean").read_text(encoding="utf-8")
    patterns = {}
    for name, edges in re.findall(r"def (\w+) : Pattern := ⟨9, (.*)⟩", source):
        data = ast.literal_eval(edges)
        if len(data) != 8 or {i for edge in data for i in edge} != set(range(9)):
            raise ValueError(name)
        patterns[canonical(data)] = name
    if len(patterns) != (19 if more else 8):
        raise ValueError(patterns)
    return patterns


def check(trees, k):
    counts = Counter()
    short = 0
    covered = []
    paths = 0
    five = 0
    balanced = 0
    unresolved = []
    four_leaf_cores = Counter()
    patterns = verified_patterns(more=k == 13)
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
        if len(ls) == 3:
            a, b, d = arms(t, deg)
            if k in (14, 15):
                covered.append((a, b, d))
            else:
                unresolved.append((a, b, d))
        vs = [v for v in range(13) if v not in ls]
        core = [(vs.index(i), vs.index(j)) for i, j in t if i in vs and j in vs]
        key = canonical(core)
        counts[f, e, key] += 1
        if k == 13 and len(ls) == 5:
            five += 1
        if k == 13 and len(ls) == 4:
            majority = max(Counter(color[v] for v in ls).values())
            if majority == 2:
                balanced += 1
            elif len(leaves(core)) == 2:
                paths += 1
            elif key in patterns:
                name = patterns[key]
                # FourPattern requires all leaves of one color for N4 and N10.
                # N10 also needs exactly five vertices of the opposite color.
                if name in ("N4", "N10") and majority != 4:
                    continue
                if name == "N10" and color.count(1 - color[ls[0]]) != 5:
                    continue
                four_leaf_cores[name] += 1
        if k == 14 and len(ls) == 4:
            if len(leaves(core)) == 2:
                paths += 1
            elif key in patterns:
                four_leaf_cores[patterns[key]] += 1
    survivors = sum(counts.values())
    remaining = survivors - len(covered) - paths - five - balanced - sum(four_leaf_cores.values())
    print(k, survivors + short, short, survivors, len(counts), remaining)
    if five:
        print("  Additional five-leaf trees covered in Lean", five)
    if paths:
        print("  Additional path cores covered in Lean", paths)
    if balanced:
        print("  Balanced four-leaf cases covered in Lean", balanced)
    if unresolved:
        print("  Unmatched spiders", sorted(unresolved))
    if four_leaf_cores:
        print("  Additional four-leaf trees by core", sorted(four_leaf_cores.items()))
    if covered:
        print("  Additional spiders covered in Lean", sorted(covered))


if __name__ == "__main__":
    trees = trees13()
    print("k  numerical  short-arm  preliminary  core/bound  unmatched")
    for k in range(13, 16):
        check(trees, k)
