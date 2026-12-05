# Topological Non-Uniqueness, Quantitative Calibration, and Complete Rigidity of Isoperimetric Hypersurfaces (MathOverflow 477492)

Self-contained Lean 4 and Mathlib resolution of [MathOverflow question 477492](https://mathoverflow.net/questions/477492) (*Is isoperimetric hypersurface unique up to homeomorphism?*, posed on August 23, 2024 by Ali Taghavi) in every dimension `n >= 2`, accompanied by the AMS LaTeX paper in `paper/mathoverflow_477492.tex` (`paper/mathoverflow_477492.pdf`).

## Main Results

We construct explicit smooth, globally uniformly elliptic (hence metrically complete), constant-outside-compact conformal Riemannian metrics `g = phi^2 g_eucl` on `R^n` and calibrate them globally via a single finite-parameter compactly supported divergence field with strict radial stability gauge.

1. **Connected non-uniqueness, Caccioppoli optimality, stability, and rigidity for `n >= 3`.** For every `n >= 3`, `R^n` admits a smooth complete flat-outside-compact metric with two connected non-homeomorphic compact embedded smooth hypersurfaces `M ~= S^{n - 1}` and `N ~= S^1 x S^{n - 2}` of equal `(n - 1)`-volume `l > 0` and equal enclosed `n`-volume `A > 0` that maximize enclosed `n`-volume among all compact embedded smooth hypersurfaces of area at most `l` and among all bounded measurable sets of Riemannian De Giorgi perimeter at most `l`, satisfy quantitative weighted `L^1` stability, and are the unique smooth minimizers up to literal point-set equality (`Mathoverflow477492.connected_isoperimetric_nonuniqueness`).
2. **Sharp dimension-two dichotomy and all-dimension resolution.** In `R^2`, every connected compact embedded smooth hypersurface is homeomorphic to `S^1`, while dropping connectedness yields a smooth complete flat-outside-compact metric whose unique smooth and Caccioppoli isoperimetric minimizers are `S^1` and a disjoint two-circle union `S^1 u S^1` with quantitative `L^1` stability (`Mathoverflow477492.dimension_two_isoperimetric_dichotomy`). Combining `n = 2` and `n >= 3` resolves MathOverflow 477492 across all `n >= 2` (`Mathoverflow477492.mathoverflow_477492`).
3. **Connected sphere-product families and arbitrary prime-cluster multiplicity.** For every `n >= 3`, a single smooth complete flat-outside-compact metric realizes `floor((n + 1) / 2)` pairwise non-homeomorphic connected smooth and Caccioppoli co-minimizers (`S^{n - 1}` and `S^p x S^{n - 1 - p}` for `1 <= p <= floor((n - 1) / 2)`) with constant-mean-curvature stationarity, quadratic tubular stability, and complete rigidity (`Mathoverflow477492.connected_sphere_product_cominimizer_family`). For all `n >= 2` and `k >= 2`, a single complete metric realizes `k` unique pairwise non-homeomorphic prime-weighted cluster co-minimizers (`Mathoverflow477492.arbitrary_multiplicity_cluster_cominimizers`).
4. **First-principles geometric measure theory and topological foundations.** Intrinsic cofactor and tangent Gram-determinant area equivalence, bi-Lipschitz completeness, Riemannian De Giorgi perimeter, chart-level Gauss-Green and regular-open rigidity, global Gagliardo-Nirenberg via Loomis-Whitney, chained-ball relative Poincare and exterior ray inequalities, elementary homotopy separation of spheres and sphere products, and dimension-two curve classification are all proved directly in `Mathoverflow477492.lean`.

## Repository Layout

- `Mathoverflow477492.lean` (7,342 lines): complete self-contained formalization (`21` public definitions, `40` exported theorems).
- `Challenge.lean` (563 lines), `Solution.lean`, and `comparator.json`: standalone problem interface and comparator specification covering all `40` exported theorems under standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `paper/mathoverflow_477492.tex` and `paper/mathoverflow_477492.pdf`: companion AMS LaTeX paper (21 pages).
- `formalization.yaml`: structured project and statement-alignment metadata for the [Palomar Registry](https://submit.palomar-registry.org/).

## Verification

```sh
lake exe cache get
lake build
```

All `40` exported theorems compile without `sorry`, `decide`, `native_decide`, heartbeat overrides, or custom axioms, depending only on `propext`, `Classical.choice`, and `Quot.sound`.

## License

Apache License 2.0 (`LICENSE`).
