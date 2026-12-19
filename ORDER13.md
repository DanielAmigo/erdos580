# Trees on 13 vertices

[Order27.lean](Erdos580/Order27.lean) completes the proof for all admissible
host sizes in `Erdos580.Order27.erdos_580_fc_tree_le_13`. The reductions below
are presented in the order they were proved.

[Order13.lean](Erdos580/Order13.lean) works under the vertex formulation of #580.
Write $k=\lfloor n/2\rfloor\ge13$ and let $r$ be the number of leaves of the tree.
The theorem `erdos_580_fc_order13` proves containment if $r\le2$ or $k+r\ge19$.
In particular, `erdos_580_fc_tree_le_13` covers all tree orders up to 13 when $n\ge32$.

[Order30.lean](Erdos580/Order30.lean) improves this to $n\ge30$. [Order28.lean](Erdos580/Order28.lean) and the modules culminating in [Order28Class.lean](Erdos580/Order28Class.lean) lower this to $n\ge28$ in `Erdos580.Order28.erdos_580_fc_tree_le_13`. The table below records the preliminary reduction before the cycle and embedding arguments.

## Necessary conditions in Lean

Suppose a tree of order 13 is missing. Orient its two color classes so that the
second contains at least as many leaves as the first, breaking ties in favor
of the larger class. Write $b$ for the number of leaves of the second class
and $p$ for the size of the first.

The theorem `residual_of_missing` produces a normalized host on $2k$ vertices.
It has a set $U$ of $k$ vertices of degree $k$ with independent complement.
The graph induced on $U$ avoids the tree obtained by removing all original
leaves in one round. Write $e$ for its edge count. Peeling the $b$ leaves and
applying the Erdős–Sós bound to the internal tree give

$$
k(k-13+b+2)+(p-1)(12-p-b)\le 2e\le (11-r)k.
$$

Each color class has degree sum 12, giving $2p\le12+r-b$ and
$2(13-p)\le12+b$. Together with the path, many-leaf and quadratic results
these yield the following alternatives.

| $k$ | $r$ | $b$ | $p$ | $e$ |
|---|---|---|---|---|
| 13 | 3 | 2 | 6 | 36–52 |
| 13 | 3 | 3 | 6 | 40–52 |
| 13 | 4 | 2 | 6 | 36–45 |
| 13 | 4 | 3 | 6 | 40–45 |
| 13 | 4 | 4 | 5 | 45 |
| 13 | 4 | 4 | 6 | 44–45 |
| 13 | 5 | 3 | 7 | 39 |
| 14 | 3 | 2 | 6 | 45–56 |
| 14 | 3 | 3 | 6 | 50–56 |
| 14 | 4 | 2 | 6 | 45–49 |
| 15 | 3 | 2 | 6 | 55–60 |
| 15 | 3 | 3 | 6 | 60 |

For $r=3$, `long_arms_of_missing` also gives a spider with sorted arm lengths
$a,b',d$ summing to 12 and $a\ge2$. A shorter arm would give a path plus a star.

## Closing all seven spiders for orders 30 and 31

[Order30.lean](Erdos580/Order30.lean) proves `erdos_580_fc_order13_k15` and
combines it with the other size results in `erdos_580_fc_tree_le_13`.
The argument is uniform over the possible arm lengths and uses no enumeration.

Suppose $k=15$. The table forces three leaves and $e\le60$. The normalized
host $H$ has $225-e$ edges. Avoiding a 13-vertex tree forces $225-e\le165$
by Erdős–Sós, hence $e=60$. The cut between $U$ and its independent
complement $S$ has $225-2e=105$ edges. The shortest arm has length 2, 3 or 4.

* **Length 2.** The other arms sum to 10. The existing dense-cycle lemma
  applies because $8\cdot14<2e$ and $9\le(15+3)/2$.
* **Length 3.** Erdős–Gallai gives a cycle of length at least 9 in $H[U]$.
  If its length is 15, a chord at cyclic distance 3 through 7 shortens it
  to a cycle of length 9 through 13. For length 14, delete the vertex off
  the cycle. The remaining graph has at least 46 edges, so a non-diagonal
  chord gives the same conclusion. For any resulting length $c$, the
  absence of this spider would force at most
  $15\max(\lfloor c/2\rfloor,15-c)\le90$ cut edges, contradicting 105.
* **Length 4.** All arms have length 4. Every vertex of $S$ has at least
  six neighbors in $U$. Otherwise deleting it would leave at least 160
  edges on 29 vertices, exceeding the Erdős–Sós bound for the missing tree.
  Call a vertex in $U$ good if it has at least four neighbors in $S$.
  Some $s\in S$ has three distinct good neighbors $x_i$, since otherwise
  the good vertices contribute at most 30 cut edges and the rest at most 45.
  Choose distinct $y_i\in S$ adjacent to $x_i$, avoiding $s$. Then choose
  distinct $z_i\in U$ adjacent to $y_i$, avoiding all three $x_i$. This
  constructs the three paths $s,x_i,y_i,z_i$. Each $z_i$ has degree 15
  in $H$, so the three final leaves can be added greedily.

For $n=30,31$ this proves the result for trees through order 13. The full
problem at those host orders also asks for trees of orders 14 and 15.

## Spiders for orders 28 and 29

[Order28.lean](Erdos580/Order28.lean) covers the spiders with arms
$(2,2,8)$ and $(2,4,6)$ in `erdos_580_fc_even_short`.

When $k=14$, a missing spider with shortest arm 2 or 3 rules out every
cycle of length at least 9 in the normalized high-degree set. A Hamiltonian
cycle can be shortened using a non-diagonal chord. A cycle of length 9
through 13 closes the length-2 case directly. For length 3, each vertex
of the independent set meeting the cycle has all its neighbors on it and
at most half its length in neighbors. Those missing the cycle have at most
five neighbors. At least one vertex misses it, since a high-degree vertex
off the cycle must have a neighbor across the cut. This gives fewer than
84 cut edges, whereas the degree sum requires at least 84.

The theorem `circumference_eight` uses Kopylov's bound on 2-connected
graphs and induction at cut vertices to give at most 49 edges on 14
vertices in the absence of such cycles. If every arm is even, all three
leaves have the same color. The preliminary table then requires at least
50 edges. For shortest arm 2 this excludes both triples above.

[Order28Three.lean](Erdos580/Order28Three.lean) covers $(2,3,7)$, $(3,3,6)$ and
$(3,4,5)$ in `erdos_580_fc_arm_three`. At least 45 edges on 14 vertices
force a cycle of length at least 8 by Kopylov's bound and a cut vertex
argument. For a missing spider with an arm of length 3 and both other arms of length at least 2 this cycle must have
length exactly 8.

Any path from the cycle to a vertex of $U$ off the cycle, using two
edges and an intermediate vertex off the cycle, gives the embedding.
The intermediate vertex can be removed from the set of high-degree
vertices used for extending leaves. Suppose no such path exists. Write
$t$ for the number of vertices of $S$ that meet the cycle. Those vertices
can only meet the cycle, so the cut has at most $8t+6(14-t)$ edges.
There are at least $196-2(49)=98$ cut edges, hence $t\ge7$.
Each of the six vertices in $U$ off the cycle then has at least seven
neighbors in $U$ and must meet the cycle. No two of those six vertices
can be adjacent, as that would give the required path. This forces at
least 42 edges to the cycle plus its eight edges, exceeding 49.

## Six caterpillars for orders 28 and 29

[Order28Path.lean](Erdos580/Order28Path.lean) proves that a graph of
order 14 with at least 45 edges contains a path on nine vertices.
Start from the cycle of length at least 8. A longer cycle already
contains the path. An 8-cycle must have an edge to an outside vertex
because otherwise there are at most $\binom{8}{2}+\binom{6}{2}=43$
edges. Append this edge to a path around the cycle.

The theorem `erdos_580_fc_path_core` applies this result to the normalized
high-degree set. Every tree whose internal vertices embed into the
nine-vertex path is covered.

## The balanced spider and the last short arm

For $(4,4,4)$ the preliminary reduction gives at least 50 internal edges.
Hence the high-degree set contains a cycle of length at least 9 by
`circumference_eight`. [Order28Balanced.lean](Erdos580/Order28Balanced.lean)
uses six certificates to find the internal spider $(3,3,3)$, then extends
the three leaves.

For $(2,5,5)$ the longest cycle must have length 8. Write $O$ for the six
vertices of $U$ off this cycle. If a cycle vertex has a neighbor $y$ in
$O$, the vertex three steps ahead cannot meet another $z$ in $O$ directly
or through $S$. Either connection gives the spider, using the cycle and
the edge to $y$ for its long arms. See
[Order28Geometry.lean](Erdos580/Order28Geometry.lean).

Consequently the vertex three steps ahead has at least six neighbors in
$S$, all unavailable to $z$. Thus $z$ has at least six neighbors in $U$
and must itself touch the cycle. Starting from one exit and repeating
this argument covers all six outside vertices.

A vertex $z$ touching consecutive cycle vertices would extend the cycle.
It therefore touches at most four, with equality only at alternating
positions. If $z$ has at most two neighbors in $O$, it must touch exactly
four cycle vertices and have eight neighbors in $S$. For any other exit
to $y$, the vertex three steps ahead then has exactly six neighbors in
$S$ and must touch $y$ too. Applying the same restriction twice excludes
$z$ from two cycle positions at distance three, contradicting alternation.
This proves `outer_degree` in [Order28Degree.lean](Erdos580/Order28Degree.lean).

Minimum degree three on $O$ gives a path on four vertices starting at
an exit. This supplies one long arm, leaving the other two on the cycle.
[Order28Spiders.lean](Erdos580/Order28Spiders.lean) combines the cases into
`erdos_580_fc_except_four` for $n\ge28$, $m\le13$ and a leaf count other
than four.

## The eight remaining internal trees

[Order28Cores.lean](Erdos580/Order28Cores.lean) proves that a graph on
14 vertices with at least 45 edges contains each of eight specified
nine-vertex trees. Its theorem `erdos_580_fc_pattern_core` applies
whenever the internal tree embeds into one of those patterns.

For each pattern, label a longest cycle first. Each certificate bounds
the number of possible edges under the assumption that the pattern is
absent. An excluded edge has an explicit embedding witness. A group can
contribute at most one edge, since each pair would either give the pattern
or insert a vertex into the longest cycle. Some certificates split into
two cases according to whether an edge is present. For the pattern
$S(1,2,2,3)$ on an 8-cycle, [Order28Fork.lean](Erdos580/Order28Fork.lean)
also distinguishes a two-step exit from a terminal exit.

Run `python scripts/generate_order28.py` to regenerate the certificates.
[Order28Cover.lean](Erdos580/Order28Cover.lean) proves the checker sound,
and `decide +kernel` checks the data in Lean. The generator is outside
the trusted proof.


## Color classes of a four-leaf core

[Order28Partition.lean](Erdos580/Order28Partition.lean) proves
`partition_of_missing` for orders 28 and 29. A missing four-leaf tree
would have two leaves of each color. Its internal tree has color classes
of sizes four and five. Each internal-tree leaf needs a distinct original
leaf of the opposite color as a neighbor, so each class contains at most
two internal-tree leaves. The five degrees on the larger side sum to
eight, forcing the sequence $1,1,2,2,2$.

The following enumeration is implemented in `python scripts/check_order28.py`.
Remove the two leaves on the larger side and replace each remaining
degree-two vertex of that side by an edge between its neighbors. This
gives a tree on four labeled vertices. Each of the 16 trees has ten
unordered choices of attachment points for the two leaves, allowing
repetition. Four choices leave three leaves on the smaller side.
The remaining 156 placements produce exactly the path and the eight
patterns above. These placements count labeled configurations of the
core, independently of the enumeration of 13-vertex trees below.

## Exhaustive classification in Lean

[Order28Label.lean](Erdos580/Order28Label.lean) labels the larger side
with the three degree-two vertices first, followed by its two leaves.
On the smaller side label the neighbors of the first vertex 0 and 1.
The next two rows can each be any of six unordered pairs. Each leaf
can meet any of the four vertices. This gives $6^2\cdot4^2=576$ cases.
These labels retain the order of the two leaves and the last two pairs,
so the count differs from the independent enumeration above.

[Order28Check.lean](Erdos580/Order28Check.lean) defines the certificate
test. [Order28Sound.lean](Erdos580/Order28Sound.lean) proves that each
accepted certificate works for every realization of its rows.

| Certificate | Cases | Reason |
|---|---:|---|
| Cut | 320 | A Boolean coloring is constant on edges and takes two values, contradicting connectivity. |
| Leaves | 4 | At least three vertices of the smaller side have degree at most one. |
| Embedding | 252 | A permutation of nine vertices preserves every edge into a target tree. |

Run `python scripts/generate_order28_labels.py` to reproduce
[Order28Labels.lean](Erdos580/Order28Labels.lean). Lean checks the table
with `decide +kernel`. [Order28Class.lean](Erdos580/Order28Class.lean)
combines exhaustiveness and soundness with the embedding results for
the nine targets and the earlier spider theorem.

## Five leaves for orders 26 and 27

[Order26Bicore.lean](Erdos580/Order26Bicore.lean) gives a stronger test
for embedding the internal tree across the cut. Let the original true
class have size $p$ and let the internal color classes have sizes $a+1$
and $b+1$. Write $E_p$ for the vertices outside $U$ with at least $p$
neighbors in $U$. Embed the internal tree with its true class in $U$
and its false class in $E_p$. Every missing true leaf can be restored
inside $U$ because its parent has at least $p$ neighbors there and at
most $p-1$ of them have been used. Restore the remaining leaves using
the full degree of their parents in $U$.

Consequently, if the tree is absent and $d_p=|E_p|\ge b$, rectangular
peeling bounds the cut size $c$ by

$$c\le 13b+a d_p-ab+(p-1)(13-d_p).$$

For five leaves the preliminary reduction forces $e=39$ and $c=91$.
The two orientations give $(p,a,b)=(7,4,2)$ and $(6,2,4)$.
The bounds are $91\le96-2d_7$ and $91\le109-3d_6$, hence
$d_7\le2$ and $d_6\le6$. These conclusions also hold when $d_p<b$.
Counting the contributions of degrees up to five, six, and at least
seven gives

$$c\le65+d_6+7d_7\le85,$$

a contradiction. [Order26Five.lean](Erdos580/Order26Five.lean) proves
this argument and combines it with the other orders in
`erdos_580_fc_five_leaves`.

## Path cores for orders 26 and 27

[Order26Path.lean](Erdos580/Order26Path.lean) proves that a graph on
13 vertices with at least 39 edges contains a path on nine vertices.
In a connected graph, adding a universal vertex gives a two-connected
graph. Any cycle of length at least ten in this graph yields the path.
Kopylov's bound handles the case of shorter cycles. For disconnected
graphs, induction on the components gives the sharp upper bound of
38 edges, attained by disjoint cliques of sizes eight and five.

Three leaves of a common color force at least 39 edges in $U$ by
the preliminary reduction. This settles every such tree whose internal
tree embeds into the nine-vertex path. The theorem
`erdos_580_fc_path_three` applies to every admissible host order.

## Strict bounds for four leaves at orders 26 and 27

[Order26Four.lean](Erdos580/Order26Four.lean) strengthens the numerical
reduction for both mixed leaf splits. Here $p=6$. Write $j$ for the
number of internal vertices on the false side minus one. For a $2+2$
split we have $j=4$. For a $3+1$ split we have $j=3$.

At the old minimum of 36 or 40 internal edges, the cut has exactly
$65+8j$ edges. The peeling inequality for eligible vertices gives
$d_6\le j$. Each of the 13 vertices outside $U$ contributes at most
five edges unless it is eligible, in which case it contributes at most
13. Equality forces exactly $j$ eligible vertices, each adjacent to all
of $U$.

Some $v$ in $U$ has at least six neighbors in $U$ by the degree sum.
Remove $v$ from the high-degree set for the embedding step. Its internal
neighbors and the $j$ full columns together with $v$ form a complete
bipartite graph. Every vertex on the latter side has at least six
neighbors in the reduced high-degree set. The two-stage extension
therefore embeds the tree, excluding equality.

The theorem `four_of_missing` gives the following possibilities. The final
column is an exploratory count after removing the path cases proved above.

| Leaf split | True class size | Internal edges in U | Types before longest-path certificates |
|---|---:|---:|---:|
| 2 + 2 | 6 | 37–45 | 25 |
| 3 + 1 | 6 | 41–45 | 25 |
| 4 + 0 | 6 | 44–45 | 4 |
| 4 + 0 | 5 | 45 | 5 |

## Closing the balanced split at orders 26 and 27

[Order26Balanced.lean](Erdos580/Order26Balanced.lean) proves
`erdos_580_fc_balanced_four` for every admissible host. Its proof
uses the same nine internal trees as for orders 28 and 29.
The color classes of the internal tree depend only on the coloring
and leaf counts, so the labeling proof applies unchanged.

If a vertex $y$ outside $U$ has at least ten neighbors in $U$, add it
to $U$. The resulting 14 vertices span at least $37+10=47$ edges,
enough to find every target. If the embedding uses $y$, its preimage
has at most two leaf children because these children have the same
color. At most eight neighbors of $y$ are already in use. Restore those
children first, then all other leaves using the high degrees in $U$.
[Order26Extra.lean](Erdos580/Order26Extra.lean) formalizes this step.

Otherwise let $d$ count the vertices outside $U$ with at least six
neighbors in $U$. There are at most $65+4d$ edges across the cut since
each of these $d$ vertices has at most nine neighbors there. For $d\ge4$
the eligible-column bound also gives at most $105-2d$ crossing edges.
If $e\le38$, the cut has at least 93 edges. The first inequality forces
$d\ge7$, while the second forces $d\le6$. Hence $e\ge39$.

## Longest-path certificates on 13 vertices

With 39 edges there is a path on at least nine vertices. Label a longest
path first. For each of its five possible orders, the certificate lists
edges that individually force the desired tree or a longer path. It
partitions the remaining possible edges into groups in which each pair
forces one of those two outcomes. Some certificates split on the presence
of an edge. In every branch, counting at most one edge per group would
give fewer than the required number of edges if the target were absent.

[Order26Cover.lean](Erdos580/Order26Cover.lean) proves the checker sound.
Run `python scripts/generate_order26.py` to reproduce the 95 certificates
in [Order26Data.lean](Erdos580/Order26Data.lean) and
[Order26More.lean](Erdos580/Order26More.lean). Lean verifies them with
`decide +kernel`. Seventeen patterns require 39 edges, N4 requires 44
and N10 requires 45 for these certificates.

[Order26Patterns.lean](Erdos580/Order26Patterns.lean) proves
`erdos_580_fc_four_pattern` under the explicit `FourPattern` condition.
For N4 all four leaves must have one color. For N10 the opposite color
class must also have size five.

## Exhaustive classification for orders 26 and 27

[TreeCatalog.lean](Erdos580/TreeCatalog.lean) proves completeness by
induction. Removing one leaf gives a smaller tree. For every possible
attachment point in each smaller representative, a certificate embeds
that representative into a larger one with a spare neighbor for the leaf.
Run `python scripts/generate_tree_catalog.py` to reproduce the 326
transitions checked in [TreeCatalogData.lean](Erdos580/TreeCatalogData.lean).
The proof covers every tree on nine vertices with 47 representatives.

[Order26Class.lean](Erdos580/Order26Class.lean) excludes 27 representatives
with at least five ends. Each end must have its own original leaf outside
the core. For N4 and N10 the four ends have the same color. Transporting
the coloring to the internal tree forces all four original leaves to have
the opposite color. For N10 the class containing the ends has size five.
Thus `classify_four` supplies the exact hypotheses of the pattern theorem
and `erdos_580_fc_four_leaves` covers all four-leaf trees of order 13.

The theorem `remaining_spiders` reduces a missing tree through order 13
on a host of order at least 26 to three arms of lengths
$2\le a\le b\le d$ with $a+b+d=12$ on a host of order 26 or 27.

## Seven spiders for orders 26 and 27

In the normalized graph on 26 vertices, let $L$ be the 13 selected vertices
of degree 13. Write $e$ for the number of edges inside $L$.
[Order26Ten.lean](Erdos580/Order26Ten.lean) applies Kopylov's bound to the
cone over a connected graph and handles disconnected graphs by induction.
A graph on 13 vertices without a ten-vertex path has at most 42 edges.
Two disjoint cliques of orders nine and four attain this bound.

For $e \ge 43$, a longest path in $L$ has 10, 11, 12 or 13 vertices.
For each of the seven spiders, deleting its three leaves gives a ten-vertex
tree. The 28 certificates in Order26ArmsA and Order26ArmsB use the verified
longest-path checker to force these trees. Regenerate the data with
`python scripts/generate_spider_cores.py`. The kernel checks the witnesses.
[Order26Dense.lean](Erdos580/Order26Dense.lean) maps the three arms into
each pattern and extends the leaves. Thus `sparse_of_missing` gives
$36 \le e \le 42$. When all arms are even, the leaves share a color,
which raises the lower bound to 40.

For a two-edge arm, `no_long_cycle_two` excludes cycles on 9 through 12
vertices by the proper cycle embedding lemma. A Hamiltonian cycle would
force the cut to have at most 78 edges.

For a three-edge arm, [Order26Three.lean](Erdos580/Order26Three.lean)
also rules out cycles of length at least eight in $L$ if the spider is
missing. A cycle of length at least nine would allow at most 78 edges
across the cut, which has $169-2e \ge 85$ edges. For an eight-cycle,
suppose no two-step path leaves the cycle and ends in $L$ outside it.
Each outside vertex in the complement of $L$ then meets at most eight
vertices of $L$ if it meets the cycle and at most five otherwise.
At least seven must meet the cycle. Each of the five remaining vertices
of $L$ therefore has at least seven neighbors in $L$, all on the cycle.
This forces at least $35+8=43$ edges, a contradiction.

## Closing the seven spiders with one chord

The proof combines two ideas from recent computational work. Section 4 of
[the orders 32 and 33 manuscript](https://github.com/jagaroth-andromeda/erdos580/blob/9d03c831b8d6aae85d09c3285911ede991d15c07/Erdos580_32_33.tex)
uses a cycle containing every selected high vertex. The marked extension
in [Target35, section 5](https://github.com/bmr3/Erdos580Public/blob/0f1078ed2/target35/Target35_public.tex)
reserves places for leaves at low vertices. For these seven spiders the
counts on the two open arcs suffice. No shortest-cycle assumption or
enumeration of gap patterns enters this argument.

[HighCycle.lean](Erdos580/HighCycle.lean) proves that a set $L$ of at
least three vertices lies on one simple cycle if every nonadjacent pair
in $L$ has degree sum at least the graph order. Add missing edges inside
$L$ and then undo them. If a cycle uses the edge being removed, its
remaining path closes through a common outside neighbor or by reversing
a segment of the path. In the normalized host every selected vertex has
degree 13, so the lemma applies even when $H[L]$ has only short cycles.

Choose a vertex $x$ with at least six neighbors in $L$, using
$2e \ge 72 > 13\cdot5$. For $(4,4,4)$ use $2e \ge 80 > 13\cdot6$
to get seven. Start the cycle at $x$. Number the other high vertices
from 1 through 12 along it. A chord from $x$ to the high vertex of rank
$r$ leaves $r-1$ and $12-r$ high vertices on the open arcs. For sorted
arms $a,b,d$ with sum 12, we need $r-1\ge a-1$ and $12-r\ge b+d-3$.
Thus $a\le r\le a+3$, and we may reverse the cycle.

| $a$ | Usable ranks in either direction | Excluded ranks |
|---|---|---|
| 2 | 2–5 and 8–11 | 1, 6, 7, 12 |
| 3 | 3–10 | 1, 2, 11, 12 |
| 4 | 4–9 | 1, 2, 3, 10, 11, 12 |

In every case $x$ has more high neighbors than excluded ranks.
[SpiderChord.lean](Erdos580/SpiderChord.lean) places the first arm
forward from $x$, the second across the chord and then forward, and the
third backwards from $x$. The first open arc needs $a-1$ internal
vertices. The other needs $(b-2)+(d-1)$ because the far chord endpoint
already belongs to the second arm. If a final parent is low, its position
does not count toward the high-vertex quota. This leaves an extra position
to receive its leaf. [MarkedSpider.lean](Erdos580/MarkedSpider.lean)
handles these reserved positions before restoring the other leaves greedily.

## Exploratory enumeration

Run `python scripts/check_order13.py` from the repository root. The script
generates 1301 unlabeled trees by successive leaf insertion and canonical
rooted encodings. It tests the numerical bounds in both orientations, then
removes three-leaf trees with a leaf adjacent to the branching vertex.
The penultimate column groups the preliminary survivors by the isomorphism type of the internal
tree and the lower bound on $e$.

| Host order | After numerical filters | Short arm removed | After both filters | Core and bound pairs | Unmatched by the script |
|---|---|---|---|---|---|
| 26–27 | 110 | 5 | 105 | 40 | 7 |
| 28–29 | 37 | 5 | 32 | 16 | 0 |
| 30–31 | 12 | 5 | 7 | 7 | 0 |

For orders 28 and 29 the 32 preliminary survivors comprise seven spiders
and 25 four-leaf trees. Six of those 25 have a path as their internal tree.
The other 19 match the eight patterns below.

| Pattern | D1 | D2 | S1124 | S116 | S1223 | S125 | S134 | S233 |
|---|---|---|---|---|---|---|---|---|
| Trees | 1 | 1 | 1 | 4 | 1 | 4 | 4 | 3 |

Lean covers every tree through order 13 for hosts of order at least 28
independently of these exploratory counts. The full vertex formulation
for orders 28 and 29 also requires trees of order 14. For orders 26 and
27 the 105 preliminary survivors include 20 five-leaf trees and 19
four-leaf trees with a path core and at least three leaves of a common
color. The balanced theorem covers 25 further trees. The script matches
the remaining 34 four-leaf trees to the pattern theorem. Only seven
spiders remain unmatched, with arm lengths $(2,2,8)$, $(2,3,7)$,
$(2,4,6)$, $(2,5,5)$, $(3,3,6)$, $(3,4,5)$ and $(4,4,4)$.
The one-chord theorem above covers all seven outside the enumeration.
