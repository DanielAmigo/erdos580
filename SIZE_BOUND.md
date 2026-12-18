# A size bound for the vertex form of Erdős #580

Let $G$ have $n$ vertices, at least $\lceil n/2\rceil$ of degree at least $\lceil n/2\rceil$. Put $k=\lfloor n/2\rfloor$. Let $T$ be a tree of order $m\le k$. The [Lean proof](Erdos580/Quadratic.lean) gives two sufficient conditions for $T$ to embed in $G$.

* For $m\ge7$, it suffices that $8km < 4k(k+9)+(m-2)(m-6)$.
* For every $m\le12$, the host hypothesis alone suffices.

The first inequality applies to arbitrarily large trees. Its leading terms give the range $m/n < 2-\sqrt{3}$ asymptotically. The second assertion includes all cases of the vertex problem for $n\le25$. Neither assertion settles the whole range $m\le k$.

## Derivation

Write $r$ for the number of leaves and $f=m-r$ for the number of internal vertices. Paths and trees with at most six internal vertices are covered by earlier results in the library. Assume $r\ge3$ and $f\ge7$.

Use the [normalization and peeling lemmas](Erdos580/Bipartite.lean) on a hypothetical counterexample. In the normalized host $H$ on $2k$ vertices, the distinguished set $L$ consists of $k$ vertices of degree $k$, and the complement of $L$ is independent. Write $e_L$ for the number of edges induced by $L$.

The internal tree cannot embed in $H[L]$, since its leaves in the original tree could then be attached greedily. The Erdős–Sós bound implies

$$2e_L\le (f-2)k.$$

Choose two leaves of the same color in a bipartition of $T$, and orient the parts so these leaves lie in the second part. Remove just these two leaves for the peeling calculation. Call the resulting part sizes $p,q$. Both are positive because an edge of the internal tree survives. The peeling lower bound gives

$$2e_L\ge k(k-m+4)+(p-1)(q-1).$$

Each original color class has degree sum $m-1$. A class with $a$ vertices and $b$ leaves has degree sum at least $2a-b$. The first class contains at most $r-2$ leaves and the second at most $r$. Hence

$$2p\le m+r-3,\qquad 2(q+2)\le m+r-1.$$

Using $p+q=m-2$ gives $|p-q|\le r-1$. Consequently

$$4(p-1)(q-1)=(m-4)^2-(p-q)^2\ge(m-4)^2-(r-1)^2.$$

Four times the lower bound minus four times the upper bound is at least

$$4k(k+9)-8km+(m-2)(m-6)+(r-3)(4k-r-1).$$

The last term is nonnegative. The strict size condition makes the expression positive, contradicting the two bounds.

## Why the result includes every tree through order 12

[Order25.lean](Erdos580/Order25.lean) handles $n\le25$. At $k\ge13$, all $m\le11$ satisfy the size condition. At $m=12$ the difference without the last term is $4k(k-15)+60$, positive for $k\ge14$.

This leaves $k=13,m=12$. The difference without the last term is $-44$. Since $f\ge7$, we have $r\le5$. For $r=4,5$ the last term exceeds 44. If $r=3$ then $T$ is a spider with ordered arm lengths $a\le b\le d$ summing to 11. An arm of length one is covered by the path-plus-star theorem.

For $a\ge2$ the two bounds give $78\le 2e_L\le91$. Indeed $p+q=10$ and $|p-q|\le2$, so $(p-1)(q-1)\ge15$ and the lower bound even gives $2e_L\ge80$. The following argument only needs 78.

The [13-vertex reduction](Erdos580/Order26Spiders.lean) deletes a vertex of internal degree at most seven, leaving a 12-vertex set $S$ with at least 32 edges. There are two possibilities.

1. If $H[S]$ has no cycle of length at least eight, the structural theorem gives either two cliques meeting in one vertex or a six-vertex path and a seven-cycle meeting at a cut vertex with a dense seven-vertex block. The existing spider embeddings apply directly inside $H$.
2. Otherwise there is a cycle of length $8\le c\le11$. A cycle of length 12 can be shortened using a chord of cyclic distance three to five. When $a=2$, the proper-cycle embedding applies. When $a=3$, absence of the spider would bound the number of crossing edges by $13\max(\lfloor c/2\rfloor,13-c)\le65$. But normalization gives $13^2-2e_L\ge78$ crossing edges.

This completes the order-12 argument. For $n=26,27$ the vertex problem also allows $m=13$, which is outside this result.

