"""Generate edge covers. Only Lean's check_sound is used in the proof."""
import ast
import itertools as it
import random
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
source = (root / "Erdos580/Order25Class.lean").read_text(encoding="utf-8")
trees = {name: ast.literal_eval(data) for name, data in
         re.findall(r"def edges_(\w+) : .*? := (.*)", source)}
path = [(0, 7), (7, 8), (8, 9), (9, 10), (10, 11)]


def code(edge):
    i, j = sorted(edge)
    return 12*i + j


def embedding(tree, edges):
    neighbors = [0]*12
    for i, j in edges:
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    parent = {b: a for a, b in tree}
    order = [0] + list(parent)
    w = [0]*8
    need = [sum(a == i for a, b in tree) for i in range(8)]

    def go(k, free):
        if k == 8:
            return True
        i = order[k]
        options = free if k == 0 else free & neighbors[w[parent[i]]]
        while options:
            bit = options & -options
            options ^= bit
            w[i] = bit.bit_length()-1
            if (neighbors[w[i]] & free).bit_count() >= need[i] and go(k+1, free ^ bit):
                return True
        return False

    return w if go(0, 4095) else None


def color(vertices, conflict, limit, trials=70):
    # Edges in a color class must be pairwise incompatible in a tree-free graph.
    best = None
    rng = random.Random(580)
    for trial in range(trials):
        groups = []
        order = vertices.copy()
        if trial:
            rng.shuffle(order)
        while order:
            if trial < 5:
                v = min(order, key=lambda a: sum((a, b) in conflict for b in order))
                order.remove(v)
            else:
                v = order.pop()
            for group in groups:
                if all((v, b) in conflict for b in group):
                    group.append(v)
                    break
            else:
                groups.append([v])
        if best is None or len(groups) < len(best):
            best = groups
        if len(best) <= limit:
            break
    if len(best) > limit:
        return None
    while len(best) < limit and any(len(g) > 2 for g in best):
        g = max(best, key=len)
        best.append(g[len(g)//2:])
        del g[len(g)//2:]
    return best


def generate(t, c):
    tree = trees[t]
    n = 7 if c == 7 else 12
    k = int(re.search(r"\| \." + t + r" +=> (\d+)", source)[1]) - (15 if c == 7 else 0)
    ring = [tuple(sorted((i, (i+1) % c))) for i in range(c)]
    base = ring + (path if c == 7 else [])
    pool = list(it.combinations(range(n), 2))
    forks = 0

    def rec(known, absent):
        nonlocal forks
        fixed = [e for e in pool if e in known or e[0] >= c]
        excluded, rest, conflict = [], [], {}
        for e in pool:
            if e in fixed or e in absent:
                continue
            w = embedding(tree, known + [e])
            if w:
                excluded.append((code(e), w))
            else:
                rest.append(e)
        for a, b in it.combinations(rest, 2):
            if a[1] == b[1] >= c and abs(a[0]-b[0]) in (1, c-1):
                w = []
            else:
                w = embedding(tree, known + [a, b])
            if w is not None:
                conflict[a, b] = conflict[b, a] = w
        groups = color(rest, conflict, k - 1 - len(fixed))
        if groups is None:
            forks += 1
            if forks > 150 or not rest:
                raise ValueError((t, c, known, absent))
            e = min(rest, key=lambda p: ([3,4,2].index(min(p[1]-p[0], c-p[1]+p[0]))
                    if p[1] < c and min(p[1]-p[0], c-p[1]+p[0]) in (2,3,4) else 4))
            return f"(.fork {code(e)} {rec(known+[e], absent)} {rec(known, absent+[e])})"
        out = [([code(e)], []) for e in fixed]
        for g in groups:
            out.append((list(map(code, g)), [conflict[p] for p in it.combinations(g, 2)]))
        return f"(.leaf {excluded} {out})".replace(" ", "").replace(".leaf[", ".leaf [").replace("][", "] [")

    data = rec(base, [])
    print(t, c, forks, len(data), flush=True)
    b = f"ring {c}" if c > 7 else f"ring 7 ++ {list(map(code,path))}"
    return f"""theorem cover_{t}_{c} : ∃ cert, check .{t} {0 if c == 7 else c} {n} {k} ({b}) [] cert := by
  refine ⟨{data}, ?_⟩
  decide +kernel

"""


if __name__ == "__main__":
    text = "import Erdos580.Order25Cover\n\nnamespace Erdos580.Order25Cover\nset_option maxHeartbeats 4000000\n\n"
    for t in trees:
        if t != "T13":
            for c in range(7, 13):
                text += generate(t, c)
    (root / "Erdos580/Order25Data.lean").write_text(text + "end Erdos580.Order25Cover\n", encoding="utf-8")

