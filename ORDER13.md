# Trees on 13 vertices

[Order13.lean](Erdos580/Order13.lean) works under the vertex formulation of #580.
Write $k=\lfloor n/2\rfloor\ge13$ and let $r$ be the number of leaves of the tree.
The theorem `erdos_580_fc_order13` proves containment if $r\le2$ or $k+r\ge19$.
In particular, `erdos_580_fc_tree_le_13` covers all tree orders up to 13 when $n\ge32$.

[Order30.lean](Erdos580/Order30.lean) improves this to $n\ge30$. The table below records the preliminary reduction before the cycle and embedding arguments.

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

## Four additional spiders for orders 28 and 29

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

[Order28Three.lean](Erdos580/Order28Three.lean) covers $(3,3,6)$ and
$(3,4,5)$ in `erdos_580_fc_arm_three`. At least 45 edges on 14 vertices
force a cycle of length at least 8 by Kopylov's bound and a cut vertex
argument. For a missing spider with shortest arm 3 this cycle must have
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

## Exploratory enumeration

Run `python scripts/check_order13.py` from the repository root. The script
generates 1301 unlabeled trees by successive leaf insertion and canonical
rooted encodings. It tests the numerical bounds in both orientations, then
removes three-leaf trees with a leaf adjacent to the branching vertex.
The penultimate column groups the preliminary survivors by the isomorphism type of the internal
tree and the lower bound on $e$.

| Host order | After numerical filters | Short arm removed | After both filters | Core and bound pairs | Still unresolved here |
|---|---|---|---|---|---|
| 26–27 | 110 | 5 | 105 | 40 | 105 |
| 28–29 | 37 | 5 | 32 | 16 | 22 |
| 30–31 | 12 | 5 | 7 | 7 | 0 |

For orders 28 and 29, the 22 remaining types comprise the spiders
$(2,3,7)$, $(2,5,5)$ and $(4,4,4)$ and 19 four-leaf trees. The latter
have eight different internal trees on nine vertices.

The seven trees in the last row are all covered by the proof above.
Lean uses none of the Python output. Passing the filters gives no evidence
that a counterexample exists.
