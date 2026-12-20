# Trees on fourteen vertices

[Order14Four.lean](Erdos580/Order14Four.lean) proves `Erdos580.Order14.remaining_four`. If a tree of order at most 14 is missing from an admissible host, the tree has order 14 and exactly four leaves. The host has order 28 through 33. The general conjecture remains open.

Write $k=\lfloor n/2\rfloor$. Normalize the host to $2k$ vertices with $k$ designated high vertices $U$ of degree $k$ and independent complement. Write $e$ for the number of edges inside $U$. The cut has $k^2-2e$ edges. A column is a vertex outside $U$, and its size is the number of its neighbors in $U$.

## Three leaves

[Order14.lean](Erdos580/Order14.lean) combines the size bound, bipartite peeling and the Erdős–Sós bound on the internal tree. The three-leaf case reduces to arms $2\le a\le b\le d$ with $a+b+d=13$. On a cycle covering $U$, a chord with high endpoints works if its two open arcs contain at least $a-1$ and $b+d-3$ high vertices in either order. [ChordRank.lean](Erdos580/ChordRank.lean) proves the criterion for arbitrary admissible orders.

The only surviving shape is $(4,4,5)$ at $k=14$, with $40\le e\le42$ and all internal degrees at most six. In [Order14Spiders.lean](Erdos580/Order14Spiders.lean) every pair of high vertices then has at least $8+8-14=2$ common neighbors outside $U$. Choose a center of internal degree six. At most one vertex has internal degree below four, since the total degree deficit from six is at most four. Grow a four-edge path inside $U$ and choose two unused high neighbors of the center. From each of these neighbors use a different common neighbor outside $U$ to reach a fresh high vertex. The resulting three arms have lengths $3,3,4$ and high endpoints. Restoring one leaf at each endpoint finishes the embedding.

## Five leaves

[Order14Five.lean](Erdos580/Order14Five.lean) works at $k=14$, the only possible order after peeling. The internal tree has nine vertices. Let $c$ count the distinct parents of the five leaves. Initially $44\le e\le49$.

* A column of size $d$ with $d+c\ge14$ forces the tree. Adding that column to $U$ gives at least 53 edges on 15 vertices, enough for the nine-vertex internal tree by Erdős–Sós. At most $6-c$ leaves share a parent. The extra vertex has at least $d-8$ free neighbors, enough to restore its leaves first.
* For a chosen coloring, restrict the cut to columns large enough to restore the leaves of the first color. Apply rectangular peeling to the internal tree and charge omitted columns at their size bound. Together with $d+c\le13$ this gives $e\ge45$. If $c\ge4$ the leaves split $3+2$ between the colors.
* For $c\le4$, deleting a vertex of minimum internal degree leaves at least 39 edges on 13 vertices. The [nine-vertex catalog](Erdos580/TreeCatalogData.lean) and the existing order-13 embeddings suffice. Each end of the internal tree needs a distinct leaf parent. The two exceptional catalog patterns have four ends of one color, which would force four original leaves of the opposite color.
* For $c=5$, peeling forces $e=49$, at least six columns of size eight, and no complete bipartite graph on five high vertices and four such columns. Their 48 or more incidences give a high vertex $x$ adjacent to at least four of them. Two of these columns have different neighborhoods, since four identical ones would violate the bipartite restriction. Remove $x$ and add those two columns. This costs at most ten edges and adds at least fourteen, so the resulting 15 vertices again span at least 53 edges. Reserve $x$ for a leaf. If both columns occur in the embedding, at most seven high vertices are occupied and the union of the two neighborhoods has size at least nine. A second free neighbor is available. The leaves have distinct parents, so this suffices.

## Reproduction

Run `lake build` and `lake env lean scripts/verify_axioms.lean`. The two top-level results are `remaining_four` and `erdos_580_fc_tree_le_14_ne_four` in the namespace `Erdos580.Order14`.

The optional command `python scripts/check_order14.py` enumerates 3,159 unlabeled trees of order 14 by leaf insertion. There are 110 with four leaves, with 31 different internal trees. Numerical peeling leaves 41 candidates for $k=16$. The counts describe the search space before any further structural reductions. The Lean proofs are independent of this enumeration.
