# Trees on 13 vertices

[Order13.lean](Erdos580/Order13.lean) works under the vertex formulation of #580.
Write $k=\lfloor n/2\rfloor\ge13$ and let $r$ be the number of leaves of the tree.
The theorem `erdos_580_fc_order13` proves containment if $r\le2$ or $k+r\ge19$.
In particular, `erdos_580_fc_tree_le_13` covers all tree orders up to 13 when $n\ge32$.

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

## Exploratory enumeration

Run `python scripts/check_order13.py` from the repository root. The script
generates 1301 unlabeled trees by successive leaf insertion and canonical
rooted encodings. It tests the numerical bounds in both orientations, then
removes three-leaf trees with a leaf adjacent to the branching vertex.
The final column groups the survivors by the isomorphism type of the internal
tree and the lower bound on $e$.

| Host order | After numerical filters | Short arm removed | Remaining trees | Core and bound pairs |
|---|---|---|---|---|
| 26–27 | 110 | 5 | 105 | 40 |
| 28–29 | 37 | 5 | 32 | 16 |
| 30–31 | 12 | 5 | 7 | 7 |

These counts guide the search. Lean uses none of the Python output. Passing
the filters gives no evidence that a counterexample exists.
