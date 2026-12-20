# Erdős Problem #580 (Loebl–Komlós–Sós Conjecture) in Lean 4

A **Lean 4** (`v4.33.1` + Mathlib `v4.33.1`) formalization of the vertex form of **Erdős Problem #580** for **every tree on at most 13 vertices, for all admissible host orders**. This includes all 2,288 tree types through order 13 and implies the conjecture for all $n \le 27$. For **trees of order 14**, the [remaining cases](ORDER14.md) have exactly four leaves and host order 28 through 33. A quadratic size bound and structural results cover further infinite families.

- **100% Lean 4 kernel verified:** 0 `sorry`, 0 `native_decide`, 0 external SAT/LRAT checkers.
- **Standard axioms only:** each of the 161 audited declarations depends only on `[propext, Classical.choice, Quot.sound]`.
- **74 modules** with targeted Mathlib imports.

---

## Problem Statement

> **Erdős Problem #580 (Loebl's conjecture, 1995):** Let $G$ be a simple graph on $n$ vertices such that at least $n/2$ vertices have degree at least $n/2$. Then $G$ contains every tree $T$ on at most $n/2$ vertices as a subgraph.

> **Loebl–Komlós–Sós conjecture (1995):** If at least $n/2$ vertices of $G$ have degree at least $k$, then $G$ contains every tree on $k + 1$ vertices.

**Status.** The vertex formulation of #580 remains open in general. Zhao (2011) proved the stronger edge formulation of Loebl's conjecture for sufficiently large orders. This is the half-order case of the general Loebl–Komlós–Sós conjecture. The reviewed [Marquez Rivera proof through 27](https://www.erdosproblemaday.com/day/580-trees-in-half-dense-graphs-every-n-up-to-27-lean-proof-rebuilt) uses compiled checks. The proof here covers $n \le 27$ using only the Lean kernel.


---

## Verified Theorems

### Size bounds for arbitrary host orders

Write $k=\lfloor n/2\rfloor$ and let $m$ be the number of vertices of the tree. In addition to the original hypotheses, any of these conditions suffices.

| Sufficient condition | Lean theorem |
|---|---|
| $m = 14$ and $n \ge 34$ | [`Erdos580.Order14.erdos_580_fc_tree_le_14`](Erdos580/Order14.lean) |
| $m \le 14$ and the tree has a number of leaves different from four | [`Erdos580.Order14.erdos_580_fc_tree_le_14_ne_four`](Erdos580/Order14Four.lean) |
| $m\le 13$ | [`Erdos580.Order27.erdos_580_fc_tree_le_13`](Erdos580/Order27.lean) |
| $m\le 12$ | `Erdos580.Quadratic.erdos_580_fc_tree_le_12` |
| $8km < 4k(k+9)+(m-2)(m-6)$ for $m\ge 7$ | `Erdos580.Quadratic.erdos_580_fc_quadratic` |

The quadratic bound alone leaves cases of order 13 for hosts of orders 26 and 27. See the [derivation and the case $k=13$](SIZE_BOUND.md).

For $m=13$ with $r$ leaves, `Erdos580.Order13.erdos_580_fc_order13` proves containment if $r\le2$ or $k+r\ge19$. [Order28Class.lean](Erdos580/Order28Class.lean) proves **all trees through order 13 for $n\ge28$** in `Erdos580.Order28.erdos_580_fc_tree_le_13`. The kernel checks the complete classification of four-leaf cores and all nine target embeddings.

For $m=13$ the final two host orders are 26 and 27. [Order26Five.lean](Erdos580/Order26Five.lean) covers all trees with at least five leaves. [Order26Path.lean](Erdos580/Order26Path.lean) also covers trees whose internal vertices embed into a nine-vertex path and whose leaves include three of one color. [Order26Balanced.lean](Erdos580/Order26Balanced.lean) covers the entire $2+2$ leaf split. [Order26Class.lean](Erdos580/Order26Class.lean) completes **all four-leaf trees** and reduces the remaining cases in Lean to seven spiders. [Order26Dense.lean](Erdos580/Order26Dense.lean) restricts a normalized counterexample to **36–42 edges** among its 13 high vertices, or **40–42** when all arms have even length. [Order27.lean](Erdos580/Order27.lean) settles all seven spiders with a single chord on a cycle covering the high vertices. For $n=28,29$ the full conjecture also requires $m=14$. See the [proof outline and exploratory counts](ORDER13.md).

### 1. Classical Extremal Graph Theory Building Blocks

| Theorem | File | Result |
|---|---|---|
| `Erdos548.tree_free_edge_bound` / `Erdos548.erdos_548` | `Erdos580/Erdos548TreeBound.lean` | **Erdős–Sós conjecture (Erdős #548):** if $G$ is $T$-free ($|V(T)| = m$), then $2e(G) \le (m - 2)|V(G)|$. (Adapted from `tadamcz/erdos548`, Apache-2.0.) |
| `Erdos580.Cycles.erdos_gallai_cycles` | `Erdos580/ErdosGallaiCycles.lean` | **Erdős–Gallai cycle theorem (1959, via Woodall 1972):** if $G$ has no simple cycle of length $> r$ ($r \ge 2$), then $2e(G) \le r(|V(G)| - 1)$. |
| `Erdos580.Cycles.proper_cycle_of_cycle_chord` / `proper_cycle_of_hamiltonian_edges` | `Erdos580/ErdosGallaiCycles.lean` | Chord splitting: a Hamiltonian graph on $c \ge 4$ vertices with $e(G) > c$ contains a proper cycle of length $\lfloor(c+3)/2\rfloor \le c' < c$. |
| `Erdos580.Cycles.non_diagonal_cycle_of_even_edges` | `Erdos580/ErdosGallaiCycles.lean` | Non-diagonal chord on even cycles: a Hamiltonian graph on even $c \ge 6$ vertices with $e(G) > c + c/2$ contains a proper cycle of length $c/2 + 2 \le c' < c$. |
| `Erdos580.Kopylov.kopylov_2connected_no_C7` | `Erdos580/Kopylov.lean` | **Kopylov's theorem (1977) for circumference $\le 6$ (all $N \ge 7$):** every 2-connected graph on $N \ge 7$ vertices with no cycle of length $\ge 7$ satisfies $2e(G) \le 6N - 12$ ($e(G) \le 3N - 6$), proved via 7-closure and 3-/2-disintegration (Ruth Luo). |
| `Erdos580.Kopylov.dirac_6_hamiltonian` / `eleven_vertex_no_C7_structure` | `Erdos580/Kopylov.lean` | **Dirac on 6 vertices & exact 11-vertex structure without $C_{\ge 7}$:** every 11-vertex graph with $e(G) \ge 28$ and no $C_{\ge 7}$ has a cut-vertex $v$ and two disjoint 5-sets with $C_6$ cycles sharing $v$. |
| `Erdos580.KopylovGeneral.kopylov_path_cycle_general` | `Erdos580/KopylovGeneral.lean` | **General Kopylov Path-to-Cycle Lemma (1977):** in any 2-connected graph, a simple path $P$ of length $m \ge 2$ with endpoint neighbor sets $A, B$ on $P$ yields a simple cycle of length $\ge \min(m+1, |A|+|B|)$, proved via minimal bridge chains (vines). |
| `Erdos580.KopylovGeneral.kopylov_2connected_no_C4` / `kopylov_2connected_general` / `kopylov_2connected_edges` | `Erdos580/KopylovGeneral.lean` | **General Kopylov's Theorem (1977) for ALL circumferences $c \ge 3$ ($k \ge 4$) and orders $N \ge k$:** every 2-connected graph on $N \ge k \ge 5$ vertices with no cycle of length $\ge k$ satisfies $e(G) \le \max\big(f(N, k, 2),\, f(N, k, \lfloor (k-1)/2 \rfloor)\big)$ where $f(N, k, a) = \binom{k-a}{2} + a(N-k+a)$, plus explicit $C_{\ge 8}$-free (`kopylov_2connected_no_C8`) and $C_{\ge 9}$-free (`kopylov_2connected_no_C9`) corollaries. |

### 2. Infinite Families (Valid for All $n$)

| Theorem | File | Covered Family (all $n$) |
|---|---|---|
| `Erdos580.erdos_580_diam_le_three` | `Erdos580/Diam3.lean` | All trees of diameter $\le 3$ (stars & double stars). |
| `Erdos580.erdos_580_diam_le_four` | `Erdos580/Diam4.lean` | All trees of diameter $\le 4$. |
| `Erdos580.Diam5.piguet_stein_diam_le_five` / `erdos_580_diam_le_five` | `Erdos580/Diam5Main.lean` | **Piguet–Stein (2008):** all trees of diameter $\le 5$ (both full Komlós–Sós for arbitrary $k$ and Erdős #580). |
| `Erdos580.Paths.erdos_580_path_plus_star` / `erdos_580_all_paths` | `Erdos580/PathsAndSmallN.lean` | **Bazgan–Li–Woźniak (2000):** all paths $P_m$ and all path-plus-star trees (including all spiders $T(1, b, d)$). |
| `Erdos580.Infinite.erdos_580_bipartite_leaf_bound` | `Erdos580/InfiniteFamilies.lean` | Master bipartite-peeling + Erdős–Sós theorem for trees with bipartition $(A, B)$ and leaf set $R_B \subseteq B$. |
| `Erdos580.Infinite.erdos_580_at_most_five_internal` | `Erdos580/InfiniteFamilies.lean` | All trees with $\le 5$ internal vertices. |
| `Erdos580.Infinite.erdos_580_diam6_caterpillars` | `Erdos580/InfiniteFamilies.lean` | All diameter-6 caterpillars. |
| `Erdos580.Infinite.erdos_580_many_leaves` | `Erdos580/InfiniteFamilies.lean` | All trees with many leaves ($3f \le m + 9$, where $f$ is the number of internal vertices). |
| `Erdos580.Infinite.erdos_580_at_most_six_internal` | `Erdos580/InfiniteFamilies.lean` | All trees with $\le 6$ internal vertices. |
| `Erdos580.Spiders.spider_two_of_proper_cycle` / `spider_two_of_hamiltonian_cycle` | `Erdos580/Spiders.lean` | Embedding 3-leaf spiders $T(2, b, d)$ from a long proper cycle (or Hamiltonian cycle with a chord) in $H[L]$. |
| `Erdos580.Spiders.spider_three_of_cycle` | `Erdos580/Spiders.lean` | Embedding 3-leaf spiders $T(3, b, d)$ from a long cycle in $H[L]$. |
| `Erdos580.Spiders.erdos_580_spider_two_sublinear` / `erdos_580_spider_three_sublinear` | `Erdos580/Spiders.lean` | Sublinear-order 3-leaf spiders $T(2, b, d)$ and $T(3, b, d)$ for all $n$. |
| `Erdos580.Caterpillars.piguet_stein_two_star_even_of_path` / `erdos_580_two_star_caterpillar_even` | `Erdos580/CaterpillarsAndRamsey.lean` | **Piguet–Stein (2008, Lemma 4):** two-star caterpillars $C(a,b,c,d,e) \in \mathcal{T}(k, \ell, c)$ with $c$ even and $c \le \ell$ (unbounded diameter, all $n$). |
| `Erdos580.Caterpillars.piguet_stein_two_star_odd_of_path` / `piguet_stein_two_star_caterpillars_of_path` | `Erdos580/CaterpillarsAndRamsey.lean` | **Piguet–Stein (2008, Lemma 5 & Theorem 2):** two-star caterpillars with $c$ odd under conditions (i)/(ii) (with formal fixes for two boundary edge cases in EJC `#R106`). |
| `Erdos580.Caterpillars.piguet_stein_ramsey_diam_le_five` | `Erdos580/CaterpillarsAndRamsey.lean` | **Piguet–Stein (2008, Corollary 3 — Ramsey):** $r(T_1, T_2) \le k + m$ for all pairs of trees of diameter $\le 5$ ($k, m \ge 1$ edges). |
| `Erdos580.Caterpillars.erdos_580_c4_free` | `Erdos580/CaterpillarsAndRamsey.lean` | **$C_4$-free graphs (girth $\ge 5$):** Erdős #580 for all $n$ and all trees $T$ via Reiman / Kővári–Sós–Turán + Cauchy–Schwarz. |

### 3. Unconditional Small-Order Results (100% Pure Kernel, 0 SAT, 0 `native_decide`)

| Theorem | File | Coverage |
|---|---|---|
| `Erdos580.Paths.erdos_580_le_17` | `Erdos580/PathsAndSmallN.lean` | All $n \le 17$ ($m \le 8$), via diameter $\le 5$ + path-plus-star. |
| `Erdos580.Infinite.erdos_580_le_19` | `Erdos580/InfiniteFamilies.lean` | All $n \le 19$ ($m \le 9$), via paths + $\le 6$ internal vertices. |
| `Erdos580.Spiders.erdos_580_le_21` | `Erdos580/Spiders.lean` | All $n \le 21$ ($m \le 10$, 201 tree types): $\le 6$ internal vertices, paths, $T(1,b,d)$, $T(3,3,3)$, and $T(2,2,5)$ / $T(2,3,4)$ via Erdős–Gallai + chord splitting. |
| `Erdos580.Order23.erdos_580_le_23` | `Erdos580/Order23.lean` | **All $n \le 23$ ($m \le 11$, 436 tree types):** closes all 235 new 11-vertex trees without enumeration or SAT — all 4-leaf ($f=7$) trees via bipartition + diameter $\le 5$; $T(2,2,6)$ and $T(2,4,4)$ via `spider_two_of_dense_L`; $T(2,3,5)$ and $T(3,3,4)$ via `non_diagonal_cycle_of_even_edges`, `spider_two_of_proper_cycle`/`spider_three_of_cycle`, and **Kopylov (`eleven_vertex_no_C7_structure`)** with explicit embeddings into two $C_6$ cycles (`embed_spider_235_of_two_C6`, `embed_spider_334_of_two_C6`). |
| `Erdos580.Order25.erdos_580_le_25` | `Erdos580/Order25.lean` | **All $n \le 25$** ($m \le 12$, 987 tree types). The new cases include 551 trees of order 12. |
| `Erdos580.Order27.erdos_580_le_27` | `Erdos580/Order27.lean` | **All $n \le 27$**. The order-13 theorem also applies to every larger host. |

For a tree of order 12 with four leaves, deleting the leaves gives an eight-vertex core. The path case is handled separately. There are twelve other possible cores. For `T13`, peeling forces at least 37 edges in the 12-vertex host of the core. Erdős–Sós gives an upper bound of 36 if the core is missing.

For the other eleven cores, `Order25Cover.check_sound` verifies certificates that bound the number of edges in a host avoiding the core. The proof groups possible edges so that at most one edge in each group can be present. Each pair in a group either supplies an explicit copy of the core together with known edges or contradicts maximality of the cycle. Some certificates split on the presence of a chord. There are six configurations per core, covering longest cycles of lengths 8 through 12 and a seven-cycle meeting a six-vertex path at a cut vertex. The remaining two-clique case follows from the centroid argument.

### 4. Exact Statement Bridges for `google-deepmind/formal-conjectures`

The `_fc_` theorems match the exact integer-statement formulation used in `FormalConjectures/ErdosProblems/580.lean` (PR `#7133`):

- `Erdos580.Infinite.komlos_sos_fc_diam_le_five` (`Erdos580/InfiniteFamilies.lean`)
- `Erdos580.Infinite.erdos_580_fc_at_most_six_internal` (`Erdos580/InfiniteFamilies.lean`)
- `Erdos580.Infinite.erdos_580_fc_many_leaves` (`Erdos580/InfiniteFamilies.lean`)
- `Erdos580.Infinite.erdos_580_fc_le_19` (`Erdos580/InfiniteFamilies.lean`)
- `Erdos580.Spiders.erdos_580_fc_le_21` (`Erdos580/Spiders.lean`)
- `Erdos580.Order27.erdos_580_fc_le_27` ([Order27.lean](Erdos580/Order27.lean))
- `Erdos580.Order25.erdos_580_fc_le_25` (`Erdos580/Order25.lean`)
- `Erdos580.Order23.erdos_580_fc_le_23` (`Erdos580/Order23.lean`)
- `Erdos580.Caterpillars.erdos_580_fc_c4_free` (`Erdos580/CaterpillarsAndRamsey.lean`)

---

## Module Architecture

```text
Erdos580.lean (root)
├── Erdos580/Diam3.lean                       (604 lines)  — Core definitions + diameter ≤ 3
│   └── Erdos580/Diam4.lean                   (714 lines)  — Diameter ≤ 4
│       └── Erdos580/Diam5.lean               (409 lines)  — Diameter ≤ 5 infrastructure
│           └── Erdos580/Diam5Proof.lean      (797 lines)
│               └── Erdos580/Diam5Main.lean  (1553 lines)  — Piguet–Stein (diameter ≤ 5)
│                   └── Erdos580/PathsAndSmallN.lean (782 lines) — Paths, path-plus-star, n ≤ 17
│                       └── Erdos580/Bipartite.lean  (859 lines) — Even reduction, normalized host, bipartite peeling
│                           ├── Erdos580/InfiniteFamilies.lean (809 lines) — ≤ 6 internal, many leaves, n ≤ 19, FC bridges
│                           └── Erdos580/ErdosGallaiCycles.lean (632 lines) — Erdős–Gallai + chord splitting + non-diagonal chords
│                               ├── Erdos580/Kopylov.lean (2225 lines) — Kopylov (c = 6), Dirac on 6 vertices, 11-vertex structure
│                               │   └── Erdos580/KopylovGeneral.lean (2125 lines) — General Kopylov (1977) for all c ≥ 3, minimal bridge chains (vines), C≥8 / C≥9 corollaries
│                               └── Erdos580/Spiders.lean (2309 lines) — Spiders T(2,b,d), T(3,b,d), n ≤ 21, FC bridge
│                                   ├── Erdos580/Order23.lean (1472 lines) — All m = 11 cases via Kopylov + n ≤ 23 + FC bridge
│                                   └── Erdos580/CaterpillarsAndRamsey.lean (1125 lines) — Two-star caterpillars, Ramsey r(T₁,T₂) ≤ k+m, C₄-free
├── Erdos580/Order25.lean                   — Orders 24 and 25 and the integer statement
│   ├── Order25Structure, Order25Trees, Order25Spiders — Structural reductions
│   ├── Order25Class                         — Classification and lower bounds
│   ├── Order25Cover, Order25Bridge           — Certificate soundness and graph interpretation
│   └── Order25Data, Order25Embed             — 66 certificates and core embeddings
├── Erdos580/Order26Spiders.lean             — Three-leaf trees at k = 13, m = 12
├── Erdos580/Order26Bicore.lean              — Restoring leaves in two stages
├── Erdos580/Order26Five.lean                — Five leaves via both color orientations
├── Erdos580/Order26Four.lean                — Strict bounds for mixed four-leaf splits
├── Erdos580/Order26Cover.lean               — Longest-path checker for Data and More
├── Erdos580/Order26Extra.lean               — Extension with one vertex of degree ten or more
├── Erdos580/Order26Balanced.lean            — All balanced four-leaf trees
├── Erdos580/Order26Patterns.lean            — Sufficient conditions for four-leaf cores
├── Erdos580/TreeCatalog.lean                — Leaf insertion and verification of TreeCatalogData
├── Erdos580/Order26Class.lean               — All four-leaf trees and reduction to seven spiders
├── Erdos580/Order26Ten.lean                 — Ten-vertex paths from 43 edges
├── Erdos580/Order26Arms{A,B}.lean           — Certificates for seven spider cores
├── Erdos580/Order26Dense.lean               — Edge bounds for a missing spider
├── Erdos580/Order26Three.lean               — Cycle bounds for arms of length two or three
├── Erdos580/HighCycle.lean                  — Ore closure for a prescribed set
├── Erdos580/MarkedSpider.lean               — Reserve leaves at low parents
├── Erdos580/SpiderChord.lean                — Embed three arms on two arcs and a chord
├── Erdos580/ChordRank.lean                  — Selecting a chord by the number of high vertices on each arc
├── Erdos580/Order14.lean                    — Necessary cases at tree order 14
├── Erdos580/Order14Spiders.lean             — All three-leaf trees at order 14
├── Erdos580/Order14Five.lean                — Five leaves and a two-vertex exchange
├── Erdos580/Order14Four.lean                — Reduction to four leaves
├── Erdos580/Order27.lean                    — All trees through order 13 and all hosts through 27
├── Erdos580/Order26Path.lean                — Path cores with three leaves of one color
├── Erdos580/Quadratic.lean                  — Size inequality and all m ≤ 12
├── Erdos580/Order13.lean                    — Necessary cases for m = 13
├── Erdos580/Order28.lean                    — Cycle bound and two even spiders
├── Erdos580/Order28Three.lean               — Two-step exits for an arm of length 3
├── Erdos580/Order28Path.lean                — Caterpillars with a nine-vertex core
├── Erdos580/Order28Cover.lean               — Certificate checker for Data and Extra
├── Erdos580/Order28Partition.lean           — Color classes of a missing four-leaf tree
├── Erdos580/Order28Cores.lean               — Eight internal trees, including the Fork cases
├── Erdos580/Order28Balanced.lean            — The spider with three equal arms
├── Erdos580/Order28Spiders.lean             — Shape, Geometry and Degree for the remaining spiders
├── Erdos580/Order28Label.lean               — Normalized labelings of nine-vertex cores
├── Erdos580/Order28Check.lean               — Certificate test for Order28Labels
├── Erdos580/Order28Sound.lean               — Soundness of the classification
├── Erdos580/Order28Class.lean               — All m ≤ 13 for n ≥ 28
├── Erdos580/Order30.lean                    — All m ≤ 13 for n ≥ 30
└── Erdos580/Erdos548TreeBound.lean          (1256 lines)  — Erdős–Sós (ported from tadamcz/erdos548)
```

---

## Build & Axiom Audit

Requires `elan` / Lean `v4.33.1` (pinned in `lean-toolchain`).

```bash
# Fetch Mathlib cache (optional, speeds up initial build)
lake exe cache get

# Build the entire library
lake build

# Audit axioms of all 161 selected declarations
lake env lean scripts/verify_axioms.lean
```

`scripts/verify_axioms.lean` prints a subset of `[propext, Classical.choice, Quot.sound]` for every audited declaration (no `sorryAx`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`).

---

### Optional reproduction of the finite data

The Lean build uses the checked-in certificates. Both Python scripts use only the standard library. The generator rewrites `Erdos580/Order25Data.lean`. Lean checks the resulting data with `decide +kernel`. Neither Python nor the search strategy is part of the proof.

```sh
python scripts/check_order25.py
python scripts/generate_order25.py
lake build Erdos580.Order25
```

## Comparison with Related Work

| Project / Reference | Approach | Scope | Trusted Computing Base |
|---|---|---|---|
| **This repository (`erdos580`)** | Structural reductions and kernel-checked edge covers (Piguet–Stein + Bazgan–Li–Woźniak + Erdős–Sós + bipartite peeling + Erdős–Gallai + **Kopylov 1977** + spiders via cycles + Ramsey + $C_4$-free) | All $m \le 13$ for all admissible $n$, plus infinite families | Lean 4 kernel only (`[propext, Classical.choice, Quot.sound]`) |
| Rafik Zeraoulia | SAT certificates | $n \le 19$ | External SAT checker |
| L. Marshall | SAT search + LRAT certificates | $n \le 21$ | External LRAT checker |
| Bhav Jain | SAT certificates | $n \le 25$ | External SAT checker |
| `bmr3/Erdos580Public` (Marquez Rivera, 2026) | Structural reductions + 84 `native_decide` certificates | $n \le 27$ | Kernel + `Lean.ofReduceBool` + `Lean.trustCompiler` |
| [Target35](https://github.com/bmr3/Erdos580Public/tree/0f1078ed2/target35) | Computer-assisted extension packaged for review | $n \le 35$ claimed | External computational checks |
| [jagaroth-andromeda](https://github.com/jagaroth-andromeda/erdos580/tree/9d03c831b8d6aae85d09c3285911ede991d15c07) | Covering cycles and chord conflicts | $n=32,33$ | Lean with compiled checks |
| `google-deepmind/formal-conjectures` | Formal statements (`sorry`) | Official statement reference | N/A |

---

## Roadmap

1. Settle the remaining four-leaf trees of order 14 for hosts of orders 28 through 33.
2. Formalize [Soffer (2000)](https://doi.org/10.1016/S0012-365X(99)00316-7) for the general Loebl–Komlós–Sós conjecture on graphs of girth at least seven.
3. Explore upstreaming `ErdosGallaiCycles` to Mathlib.

---

## Attribution & License

Licensed under the **Apache License 2.0** (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).

- `Erdos580/Erdos548TreeBound.lean` is adapted from [`tadamcz/erdos548`](https://github.com/tadamcz/erdos548) (commit `4d1fc53`, **Apache-2.0**), ported to Lean `v4.33.1` / Mathlib `v4.33.1` with targeted imports.
- The normalized host reduction and bipartite peeling infrastructure in `Erdos580/Bipartite.lean` and `Erdos580/InfiniteFamilies.lean` builds on classical Loebl–Komlós–Sós techniques and public structural ideas documented in `bmr3/Erdos580Public`.
