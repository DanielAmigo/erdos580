"""Independent data check for Order25Class. No role in the Lean proof."""
import ast
import re
from pathlib import Path


def canonical(edges):
    """Minimum parenthesis encoding over all choices of root."""
    graph = [[] for _ in range(len(edges) + 1)]
    for i, j in edges:
        graph[i].append(j)
        graph[j].append(i)

    def rooted(v, parent):
        children = sorted(rooted(w, v) for w in graph[v] if w != parent)
        return "(" + "".join(children) + ")"

    return min(rooted(v, None) for v in range(len(graph)))


def leaves(edges):
    return [i for i in range(len(edges) + 1) if sum(i in p for p in edges) == 1]


def enumerate_cores():
    # Removing a leaf gives a smaller tree, so this generates every type.
    trees = {"()": []}
    total = 1
    for n in range(2, 13):
        trees = {canonical(t): t for tree in trees.values() for v in range(n - 1)
                 for t in [tree + [(v, n - 1)]]}
        total += len(trees)
        if n == 8:
            cores = {k for k, t in trees.items() if 3 <= len(leaves(t)) <= 4}
    if total != 987 or len(cores) != 12:
        raise ValueError((total, len(cores)))
    return cores


def main():
    source = (Path(__file__).resolve().parents[1] / "Erdos580" /
              "Order25Class.lean").read_text(encoding="utf-8")
    remaining = enumerate_cores()
    print("Core   Required  Peeling")
    for name, data in re.findall(r"def edges_(\w+) : .*? := (.*)", source):
        edges = ast.literal_eval(data)
        remaining.remove(canonical(edges))
        pattern = r"\| \." + name + r" +=> "
        colors = ast.literal_eval(re.search(pattern + r"!(.*)", source)[1].title())
        required = int(re.search(pattern + r"(\d+)", source)[1])
        if len(colors) != 8 or any(colors[i] == colors[j] for i, j in edges):
            raise ValueError(f"Bad coloring for {name}")
        # Each core leaf needs at least one of the four removed leaves.
        forced = [colors[i] for i in leaves(edges)]
        c = sum(colors)
        possible = range(forced.count(False), 5 - forced.count(True))
        bound = min((12 * (r + 2) + (8 - c + 4 - r - 1) * (c - 1) + 1) // 2
                    for r in possible)
        print(f"{name:6} {required:8} {bound:8}")
        if required > bound:
            raise ValueError(f"Insufficient bound for {name}")
    if remaining:
        raise ValueError(f"Missing cores {remaining}")


if __name__ == "__main__":
    main()
