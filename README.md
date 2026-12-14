# Erdős Problem 1127 in Lean 4: Davies's Theorem on Distinct-Distance Partitions of the Plane

A complete Lean 4 / Mathlib formalization, with no `sorry` and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`, of **Davies's theorem (1972)** as recorded in `google-deepmind/formal-conjectures` (`Erdos1127.erdos_1127.variants.davies`):

> Assuming the continuum hypothesis ($\mathfrak{c} = \aleph_1$), the Euclidean plane $\mathbb{R}^2$ can be partitioned into countably many sets each having pairwise distinct distances.

Prepared for the [Palomar Registry](https://palomar-registry.org/).

## Statement

| Lean declaration (in [`Challenge.lean`](Challenge.lean)) | Statement |
| --- | --- |
| `Erdos1127.erdos_1127.variants.davies` | `𝔠 = ℵ_ 1 → Decomposable 2` |

where `Decomposable n` asserts the existence of $A : \mathbb{N} \to \operatorname{Set} (\operatorname{EuclideanSpace} \mathbb{R} (\operatorname{Fin} n))$ with $\bigcup_i A_i = \operatorname{Set.univ}$ such that each $A_i$ has `PairwiseDistinctDistances` (every equal non-zero distance realised by pairs $\{x, y\}, \{z, w\} \subseteq A_i$ forces $\{x, y\} = \{z, w\}$).

The declaration `Erdos1127.erdos_1127.variants.davies` (together with `PairwiseDistinctDistances` and `Erdos1127.Decomposable`) is copied verbatim in name and type from `FormalConjectures/ErdosProblems/1127.lean` and `FormalConjecturesForMathlib/Geometry/Metric.lean` in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

## Proof Architecture

Rather than appealing to general algebraic closures or Zariski-style field extensions, the formalization follows Davies (1972) using elementary iterated quadratic extensions of subfields of $\mathbb{R}$:

1. **Square-root-closed subfields (`Erdos1127Davies/SqrtSubfield.lean`)**: Defines `fieldSqrtStep` (adding $0, 1$, field operations, and $\sqrt{\cdot}$) and iterates it $\omega$ times to obtain `sqrtClosure S : Subfield ℝ`, proving countability preservation, commutation with directed unions (`mem_sqrtClosure_iUnion_of_directed`), and quadratic closure (`mem_sqrtClosure_of_quadratic`).
2. **Plane geometry over a quadratically closed subfield (`Erdos1127Davies/Geometry.lean`)**: Defines `KLine K`, orthogonal reflection `KLine.reflect`, perpendicular bisectors `KLine.bisector`, and `KCircle K`. Proves every intersection of two distinct `K`-lines, a `K`-line and a `K`-circle, or two non-concentric `K`-circles lies in $K^2$, yielding uniqueness of passing circles/lines for points outside $K^2$.
3. **Transfinite coloring under CH (`Erdos1127Davies/Coloring.lean`)**: Filters $\mathbb{R}$ via a bijection $e : \mathbb{R} \simeq \omega_1$ into an $\omega_1$-chain of countable subfields $K_\alpha$ and countable plane slices $M_\alpha = K_\alpha^2$. Defines `stageColor` by transfinite recursion along $\omega_1$, inductively preserving pairwise distinct distances on color classes in $M_\alpha$ and finiteness of `ReflColors (M e α) L χ` across every $K_\alpha$-line $L$.
4. **Main theorem (`Erdos1127Davies/Main.lean`, `Solution.lean`)**: Transfers `globalColor` along coordinate projection `EuclideanSpace ℝ (Fin 2) → ℝ × ℝ` to prove `Davies.decomposable_two` and `Erdos1127.erdos_1127.variants.davies`.

## Layout

- `Challenge.lean` — the statement of record (audit this file)
- `Solution.lean` — proves `Erdos1127.erdos_1127.variants.davies` from `Erdos1127Davies`
- `Erdos1127Davies/SqrtSubfield.lean` — countable square-root-closed subfields of `ℝ`
- `Erdos1127Davies/Geometry.lean` — `K`-lines, reflections, bisectors, `K`-circles, and intersections
- `Erdos1127Davies/Coloring.lean` — $\omega_1$-filtration, greedy successor step, and limit coherence
- `Erdos1127Davies/Main.lean` — transfer to `EuclideanSpace ℝ (Fin 2)`
- `comparator.json` — Comparator target configuration
- `formalization.yaml` — Palomar v0.4 metadata

## Verification

Check locally with Palomar Kit (serial mode on 8 GB RAM machines):

```bash
lake --wfail build
lake comparator
palomar-kit check --full --no-sandbox
```

## Submit

Push, wait for the `CI` and `Palomar preflight` workflows to pass, then submit at
<https://submit.palomar-registry.org/>.
