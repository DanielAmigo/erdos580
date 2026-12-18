"""Cross-check the colored core reduction in Order28Partition."""
from collections import Counter
from itertools import combinations, combinations_with_replacement

from check_order13 import verified_patterns
from check_order25 import canonical


def check():
    patterns = verified_patterns()
    patterns[canonical([(i, i + 1) for i in range(8)])] = "P9"
    counts = Counter()
    # Suppress the three degree-two vertices on the five-vertex side.
    # Their distinct neighbor pairs must connect the four remaining vertices.
    for pairs in combinations(combinations(range(4), 2), 3):
        if len(set().union(*pairs)) != 4:
            continue  # Three distinct pairs on fewer vertices form a triangle.
        edges = [(v, i) for i, pair in enumerate(pairs, 4) for v in pair]
        for x, y in combinations_with_replacement(range(4), 2):
            tree = edges + [(x, 7), (y, 8)]
            degree = Counter(v for v, _ in tree)
            if sum(d == 1 for d in degree.values()) > 2:
                continue
            counts[patterns[canonical(tree)]] += 1
    if set(counts) != set(patterns.values()):
        raise ValueError(counts)
    return counts


if __name__ == "__main__":
    counts = check()
    print(sum(counts.values()), "placements across", len(counts), "core types")
    print(sorted(counts.items()))
