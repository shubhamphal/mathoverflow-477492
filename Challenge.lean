module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace Mathoverflow477492

open MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal Topology

def IsSmoothRiemannianMetric (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, ContDiff ℝ ∞ (fun x => g x i j)) ∧
  ∀ x : EuclideanSpace ℝ (Fin n), (g x).PosDef

def IsUniformlyEllipticMetric (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
    ∀ x v : EuclideanSpace ℝ (Fin n),
      c₁ * ‖v‖ ^ 2 ≤ dotProduct v.ofLp ((g x).mulVec v.ofLp) ∧
      dotProduct v.ofLp ((g x).mulVec v.ofLp) ≤ c₂ * ‖v‖ ^ 2

def IsFlatOutsideCompact (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ R c : ℝ, 0 ≤ R ∧ 0 < c ∧
    ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ →
      g x = (c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)

def conformalMetric (n : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (φ x ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)

noncomputable def riemannianCurveLength (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1,
    Real.sqrt (dotProduct (deriv γ t).ofLp ((g (γ t)).mulVec (deriv γ t).ofLp))

noncomputable def riemannianDist (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
    ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ L = riemannianCurveLength n g γ}

def IsCompactEmbeddedHypersurface (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  P.Nonempty ∧ IsCompact P ∧
  ∀ x ∈ P, ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ fderiv ℝ f x ≠ 0 ∧
    U ∩ P = {y ∈ U | f y = 0}

def IsBoundedComplementRegion (n : ℕ) (P Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ frontier Ω = P

def HasUniqueBoundedComplementRegion (n : ℕ) (P Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsBoundedComplementRegion n P Ω ∧
  ∀ Ω' : Set (EuclideanSpace ℝ (Fin n)), IsBoundedComplementRegion n P Ω' → Ω' = Ω

def IsUnitNormalAt (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n)))
    (x ν : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ P ∧ ‖ν‖ = 1 ∧ ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ U ∩ P = {y ∈ U | f y = 0} ∧
    ∃ c : ℝ, c ≠ 0 ∧ ∀ w : EuclideanSpace ℝ (Fin n), fderiv ℝ f x w = c * inner ℝ ν w

noncomputable def hypersurfaceAreaDensity (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (P : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup {s : ℝ | ∃ ν : EuclideanSpace ℝ (Fin n), IsUnitNormalAt n P x ν ∧
    s = Real.sqrt (dotProduct ν.ofLp ((g x).adjugate.mulVec ν.ofLp))}

noncomputable def riemannianHypersurfaceArea (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (P : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ∫⁻ x in P, ENNReal.ofReal (hypersurfaceAreaDensity n g P x)
    ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n)))

noncomputable def riemannianVolume (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ENNReal.ofReal (Real.sqrt (g x).det) ∂volume

noncomputable def euclideanDivergence (n : ℕ)
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ X x (EuclideanSpace.single i 1)).ofLp i

def IsRiemannianSubunitFieldOn (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧ tsupport X ⊆ U ∧
  ∀ x : EuclideanSpace ℝ (Fin n), dotProduct (X x).ofLp ((g x).mulVec (X x).ofLp) ≤ 1

noncomputable def riemannianRelativePerimeter (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Ω U : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨆ X ∈ {X | IsRiemannianSubunitFieldOn n g U X},
    ENNReal.ofReal (∫ x in Ω,
      euclideanDivergence n (fun y => Real.sqrt (g y).det • X y) x ∂volume)

noncomputable def riemannianDeGiorgiPerimeter (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  riemannianRelativePerimeter n g Ω univ

def IsIsoperimetricHypersurface (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (ℓ A : ℝ)
    (P Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCompactEmbeddedHypersurface n P ∧
  IsBoundedComplementRegion n P Ω ∧
  riemannianHypersurfaceArea n g P = ENNReal.ofReal ℓ ∧
  riemannianVolume n g Ω = ENNReal.ofReal A ∧
  ∀ P' Ω' : Set (EuclideanSpace ℝ (Fin n)),
    IsCompactEmbeddedHypersurface n P' →
    IsBoundedComplementRegion n P' Ω' →
    riemannianHypersurfaceArea n g P' ≤ ENNReal.ofReal ℓ →
    riemannianVolume n g Ω' ≤ ENNReal.ofReal A

def IsCaccioppoliIsoperimetric (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (ℓ A : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  MeasurableSet Ω ∧ Bornology.IsBounded Ω ∧
  riemannianDeGiorgiPerimeter n g Ω = ENNReal.ofReal ℓ ∧
  riemannianVolume n g Ω = ENNReal.ofReal A ∧
  ∀ Ω' : Set (EuclideanSpace ℝ (Fin n)),
    MeasurableSet Ω' → Bornology.IsBounded Ω' →
    riemannianDeGiorgiPerimeter n g Ω' ≤ ENNReal.ofReal ℓ →
    riemannianVolume n g Ω' ≤ ENNReal.ofReal A

def unitSphere (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

def IsNullhomotopicMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∃ (y₀ : Y) (H : ℝ × X → Y),
    Continuous H ∧ (∀ x : X, H (0, x) = f x) ∧ ∀ x : X, H (1, x) = y₀

theorem isUnitNormalAt_eq_or_eq_neg {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {x ν₁ ν₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : IsUnitNormalAt n P x ν₁) (h₂ : IsUnitNormalAt n P x ν₂) :
    ν₁ = ν₂ ∨ ν₁ = -ν₂ := by
  sorry

theorem exists_isUnitNormalAt_of_hypersurface {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hP : IsCompactEmbeddedHypersurface n P) (hx : x ∈ P) :
    ∃ ν : EuclideanSpace ℝ (Fin n), IsUnitNormalAt n P x ν := by
  sorry

theorem hypersurfaceAreaDensity_eq_of_isUnitNormalAt {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {P : Set (EuclideanSpace ℝ (Fin n))} {x ν : EuclideanSpace ℝ (Fin n)}
    (hν : IsUnitNormalAt n P x ν) :
    hypersurfaceAreaDensity n g P x =
      Real.sqrt (dotProduct ν.ofLp ((g x).adjugate.mulVec ν.ofLp)) := by
  sorry

theorem hypersurfaceAreaDensity_eq_gram_det {n : ℕ} (hn : 1 ≤ n)
    {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (e : Fin (n - 1) → EuclideanSpace ℝ (Fin n))
    (he_orth : ∀ a : Fin (n - 1), inner ℝ ν (e a) = 0)
    (he_onb : Orthonormal ℝ e) :
    Real.sqrt (dotProduct ν.ofLp (g.adjugate.mulVec ν.ofLp)) =
      Real.sqrt (Matrix.det fun a b : Fin (n - 1) =>
        dotProduct (e a).ofLp (g.mulVec (e b).ofLp)) := by
  sorry

theorem conformalMetric_isSmooth {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ x, 0 < φ x) :
    IsSmoothRiemannianMetric n (conformalMetric n φ) := by
  sorry

theorem conformalMetric_isUniformlyElliptic {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hφ : ∀ x, c₁ ≤ φ x ∧ φ x ≤ c₂) :
    IsUniformlyEllipticMetric n (conformalMetric n φ) := by
  sorry

theorem conformalMetric_isFlatOutsideCompact {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c)
    (hφ : ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → φ x = c) :
    IsFlatOutsideCompact n (conformalMetric n φ) := by
  sorry

theorem conformalMetric_hypersurfaceArea {n : ℕ} (hn : 1 ≤ n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsCompactEmbeddedHypersurface n P) (hpos : ∀ x, 0 < φ x) :
    riemannianHypersurfaceArea n (conformalMetric n φ) P =
      ∫⁻ x in P, ENNReal.ofReal (φ x ^ (n - 1))
        ∂(Measure.euclideanHausdorffMeasure (n - 1)) := by
  sorry

theorem conformalMetric_volume {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hpos : ∀ x, 0 < φ x) :
    riemannianVolume n (conformalMetric n φ) Ω =
      ∫⁻ x in Ω, ENNReal.ofReal (φ x ^ n) ∂volume := by
  sorry

theorem conformalMetric_volume_eq_ofReal {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hcont : Continuous φ) (hpos : ∀ x, 0 < φ x)
    (hmeas : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω) :
    riemannianVolume n (conformalMetric n φ) Ω =
      ENNReal.ofReal (∫ x in Ω, φ x ^ n ∂volume) := by
  sorry

theorem riemannianDist_biLipschitz_and_complete {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hcont : ∀ i j : Fin n, Continuous fun x => g x i j)
    (hell : ∀ x v : EuclideanSpace ℝ (Fin n),
      c₁ * ‖v‖ ^ 2 ≤ dotProduct v.ofLp ((g x).mulVec v.ofLp) ∧
      dotProduct v.ofLp ((g x).mulVec v.ofLp) ≤ c₂ * ‖v‖ ^ 2) :
    (∀ x y, Real.sqrt c₁ * dist x y ≤ riemannianDist n g x y ∧
      riemannianDist n g x y ≤ Real.sqrt c₂ * dist x y) ∧
    (∀ x y, riemannianDist n g x y = riemannianDist n g y x) ∧
    (∀ x y z, riemannianDist n g x z ≤ riemannianDist n g x y + riemannianDist n g y z) ∧
    (∀ x y, riemannianDist n g x y = 0 ↔ x = y) ∧
    ∀ u : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ ε > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, riemannianDist n g (u p) (u q) < ε) →
      ∃ x : EuclideanSpace ℝ (Fin n),
        Tendsto (fun k => riemannianDist n g (u k) x) atTop (nhds 0) := by
  sorry

theorem riemannianRelativePerimeter_sum_le {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {ι : Type*} (s : Finset ι)
    (V : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hVU : ∀ i ∈ s, V i ⊆ U) (hdisj : (s : Set ι).PairwiseDisjoint V) :
    (∑ i ∈ s, riemannianRelativePerimeter n g Ω (V i)) ≤
      riemannianRelativePerimeter n g Ω U := by
  sorry

theorem conformal_div_pairing_le_relativePerimeter {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ x, 0 < φ x)
    (hZ : ContDiff ℝ ∞ Z) (hsupp : HasCompactSupport Z) (htsupp : tsupport Z ⊆ U)
    (hnorm : ∀ x, ‖Z x‖ ≤ φ x ^ (n - 1)) :
    ENNReal.ofReal (∫ x in Ω, euclideanDivergence n Z x ∂volume) ≤
      riemannianRelativePerimeter n (conformalMetric n φ) Ω U := by
  sorry

theorem conformal_relativePerimeter_ge_mul_euclidean {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {Ω U : Set (EuclideanSpace ℝ (Fin n))} {c : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ x, 0 < φ x) (hc : 0 < c) (hlow : ∀ x ∈ U, c ≤ φ x) :
    ENNReal.ofReal (c ^ (n - 1)) *
        riemannianRelativePerimeter n (conformalMetric n (fun _ => 1)) Ω U ≤
      riemannianRelativePerimeter n (conformalMetric n φ) Ω U := by
  sorry

theorem lintegral_euclideanHausdorffMeasure_openEmbedding {n : ℕ} (hn : 1 ≤ n)
    {W : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hW : IsOpen W)
    {Φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    (hC1 : ContDiffOn ℝ 1 Φ W) (hInj : InjOn Φ W)
    (hImm : ∀ u ∈ W, Function.Injective (fderiv ℝ Φ u))
    (h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ x in Φ '' W, h x ∂(Measure.euclideanHausdorffMeasure (n - 1)) =
      ∫⁻ u in W, h (Φ u) * ENNReal.ofReal (Real.sqrt (Matrix.det fun a b : Fin (n - 1) =>
        inner ℝ (fderiv ℝ Φ u (EuclideanSpace.single a 1))
          (fderiv ℝ Φ u (EuclideanSpace.single b 1)))) ∂volume := by
  sorry

theorem volume_eq_zero_of_hypersurface {n : ℕ} (hn : 1 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsCompactEmbeddedHypersurface n P) :
    volume P = 0 := by
  sorry

theorem conformal_deGiorgiPerimeter_le_hypersurfaceArea {n : ℕ} (hn : 2 ≤ n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ x, 0 < φ x)
    {P Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsCompactEmbeddedHypersurface n P) (hΩ : IsBoundedComplementRegion n P Ω) :
    riemannianHypersurfaceArea n (conformalMetric n φ) P < ⊤ ∧
    riemannianDeGiorgiPerimeter n (conformalMetric n φ) Ω ≤
      riemannianHypersurfaceArea n (conformalMetric n φ) P ∧
    (riemannianDeGiorgiPerimeter n (conformalMetric n φ) Ω =
      riemannianHypersurfaceArea n (conformalMetric n φ) P ↔
        Ω = interior (closure Ω)) := by
  sorry

theorem eq_of_regularOpen_symmDiff_volume_zero {n : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsOpen Ω₁) (h₂ : IsOpen Ω₂)
    (hreg₁ : Ω₁ = interior (closure Ω₁)) (hreg₂ : Ω₂ = interior (closure Ω₂))
    (hnull : volume (symmDiff Ω₁ Ω₂) = 0) :
    Ω₁ = Ω₂ ∧ frontier Ω₁ = frontier Ω₂ := by
  sorry

theorem exists_smooth_approx_of_euclideanRelativePerimeter {n : ℕ} (hn : 1 ≤ n)
    {Ω U V : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (hU : IsOpen U) (hV : IsOpen V)
    (hV_bdd : Bornology.IsBounded V) (hVU : closure V ⊆ U)
    {P₀ : ℝ} (hP₀ : 0 ≤ P₀)
    (hP : riemannianRelativePerimeter n (conformalMetric n (fun _ => 1)) Ω U ≤
      ENNReal.ofReal P₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ u ∧
      (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
      (Bornology.IsBounded Ω → HasCompactSupport u) ∧
      (∫ x in V, |u x - Ω.indicator (fun _ => (1 : ℝ)) x| ∂volume < ε) ∧
      (∫ x in V, ‖fderiv ℝ u x‖ ∂volume ≤ P₀) := by
  sorry

theorem gagliardo_nirenberg_smooth {n : ℕ} (hn : 2 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ 1 w)
    (hsupp : HasCompactSupport w) (hnonneg : ∀ x, 0 ≤ w x) :
    (∫ x, (w x) ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂volume) ≤
      (∫ x, ‖fderiv ℝ w x‖ ∂volume) ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
  sorry

theorem euclidean_isoperimetric_inequality {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    {P₀ : ℝ} (hP₀ : 0 ≤ P₀)
    (hP : riemannianDeGiorgiPerimeter n (conformalMetric n (fun _ => 1)) Ω ≤
      ENNReal.ofReal P₀) :
    volume.real Ω ≤ P₀ ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
  sorry

theorem ball_relative_poincare (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R →
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (P₀ : ℝ),
        MeasurableSet Ω → 0 ≤ P₀ →
        riemannianRelativePerimeter n (conformalMetric n (fun _ => 1)) Ω (Metric.ball c R) ≤
          ENNReal.ofReal P₀ →
        min (volume.real (Ω ∩ Metric.ball c R)) (volume.real (Metric.ball c R \ Ω)) ≤
          C * R * P₀ := by
  sorry

theorem ball_chain_relative_poincare {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (q : Fin L → EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {U K : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hK : MeasurableSet K)
    (hBU : ∀ j : Fin L, Metric.ball (q j) R ⊆ U)
    (hKB : K ⊆ ⋃ j : Fin L, Metric.ball (q j) R)
    (hchain : ∀ j : ℕ, (hj : j + 1 < L) →
      (Metric.ball (q ⟨j, Nat.lt_of_succ_lt hj⟩) R ∩
        Metric.ball (q ⟨j + 1, hj⟩) R).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (P₀ : ℝ),
      MeasurableSet Ω → 0 ≤ P₀ →
      riemannianRelativePerimeter n (conformalMetric n (fun _ => 1)) Ω U ≤
        ENNReal.ofReal P₀ →
      min (volume.real (Ω ∩ K)) (volume.real (K \ Ω)) ≤ C * P₀ := by
  sorry

theorem exterior_ray_volume_le_perimeter {n : ℕ} (hn : 1 ≤ n) (i₀ : Fin n)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E)
    (hout : ∀ x ∈ E, ∀ t : ℝ, |x i₀| ≤ |t| →
      WithLp.toLp 2 (Function.update x.ofLp i₀ t) ∈ E)
    {H : ℝ} (hH : 0 < H)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    {P₀ : ℝ} (hP₀ : 0 ≤ P₀)
    (hP : riemannianRelativePerimeter n (conformalMetric n (fun _ => 1)) Ω E ≤
      ENNReal.ofReal P₀) :
    volume.real (Ω ∩ E ∩ {x : EuclideanSpace ℝ (Fin n) | |x i₀| < H}) ≤ H * P₀ := by
  sorry

theorem unitSphere_nonempty_compact (d : ℕ) :
    (unitSphere d).Nonempty ∧ IsCompact (unitSphere d) := by
  sorry

theorem unitSphere_isConnected {d : ℕ} (hd : 1 ≤ d) :
    IsConnected (unitSphere d) := by
  sorry

theorem sphere_map_nullhomotopic_of_lt {k m : ℕ} (hkm : k < m)
    (f : unitSphere k → unitSphere m) (hf : Continuous f) :
    IsNullhomotopicMap f := by
  sorry

theorem sphere_id_not_nullhomotopic {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsNullhomotopicMap (id : unitSphere k → unitSphere k) := by
  sorry

theorem sphere_not_homeo_sphere_prod {d p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p + q = d) :
    ¬ Nonempty (unitSphere d ≃ₜ unitSphere p × unitSphere q) := by
  sorry

theorem sphere_prod_not_homeo_of_lt {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁) (h12 : p₁ < p₂) (h2 : p₂ ≤ q₂) :
    ¬ Nonempty (unitSphere p₁ × unitSphere q₁ ≃ₜ unitSphere p₂ × unitSphere q₂) := by
  sorry

theorem disjoint_union_connected_not_homeo_of_card_ne {E : Type*} [TopologicalSpace E]
    {r₁ r₂ : ℕ} (hr : r₁ ≠ r₂)
    (C₁ : Fin r₁ → Set E) (C₂ : Fin r₂ → Set E)
    (hcl₁ : ∀ i, IsClosed (C₁ i)) (hcl₂ : ∀ j, IsClosed (C₂ j))
    (hconn₁ : ∀ i, IsConnected (C₁ i)) (hconn₂ : ∀ j, IsConnected (C₂ j))
    (hdisj₁ : Pairwise fun i₁ i₂ => Disjoint (C₁ i₁) (C₁ i₂))
    (hdisj₂ : Pairwise fun j₁ j₂ => Disjoint (C₂ j₁) (C₂ j₂)) :
    ¬ Nonempty ((⋃ i : Fin r₁, C₁ i) ≃ₜ (⋃ j : Fin r₂, C₂ j)) := by
  sorry

theorem hasUniqueBoundedComplementRegion_of_connected_compl {n : ℕ}
    {P Ω U_ext : Set (EuclideanSpace ℝ (Fin n))}
    (hP : P.Nonempty) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_conn : IsConnected Ω) (hfr : frontier Ω = P)
    (hU_open : IsOpen U_ext) (hU_unbdd : ¬ Bornology.IsBounded U_ext)
    (hU_conn : IsConnected U_ext)
    (hcompl : Pᶜ = Ω ∪ U_ext) (hdisj : Disjoint Ω U_ext) :
    HasUniqueBoundedComplementRegion n P Ω := by
  sorry

theorem exists_prime_cluster_weights (k : ℕ) (hk : 2 ≤ k) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (blocks : Fin k → Finset (Fin m)),
      (∀ i : Fin m, 0 < w i ∧ w i ≤ 1) ∧
      (∀ a : Fin k, 1 ≤ (blocks a).card) ∧
      Function.Injective (fun a : Fin k => (blocks a).card) ∧
      (∀ a : Fin k, ∑ i ∈ blocks a, w i = 1) ∧
      ∀ S : Finset (Fin m), (∑ i ∈ S, w i = 1) ↔ ∃ a : Fin k, S = blocks a := by
  sorry

theorem connected_compact_hypersurface_dim2_homeo_circle
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsCompactEmbeddedHypersurface 2 P) (hconn : IsConnected P) :
    Nonempty (P ≃ₜ unitSphere 1) := by
  sorry

theorem no_connected_nonhomeomorphic_dim2
    {M N : Set (EuclideanSpace ℝ (Fin 2))}
    (hM : IsCompactEmbeddedHypersurface 2 M) (hM_conn : IsConnected M)
    (hN : IsCompactEmbeddedHypersurface 2 N) (hN_conn : IsConnected N) :
    Nonempty (M ≃ₜ N) := by
  sorry

theorem connected_isoperimetric_nonuniqueness (n : ℕ) (hn : 3 ≤ n) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (M N ΩM ΩN : Set (EuclideanSpace ℝ (Fin n))) (ℓ A : ℝ)
      (w_stab : EuclideanSpace ℝ (Fin n) → ℝ),
      IsSmoothRiemannianMetric n g ∧
      IsUniformlyEllipticMetric n g ∧
      IsFlatOutsideCompact n g ∧
      0 < ℓ ∧ 0 < A ∧
      IsConnected M ∧ IsConnected N ∧
      Nonempty (M ≃ₜ unitSphere (n - 1)) ∧
      Nonempty (N ≃ₜ unitSphere 1 × unitSphere (n - 2)) ∧
      ¬ Nonempty (M ≃ₜ N) ∧
      HasUniqueBoundedComplementRegion n M ΩM ∧
      HasUniqueBoundedComplementRegion n N ΩN ∧
      IsIsoperimetricHypersurface n g ℓ A M ΩM ∧
      IsIsoperimetricHypersurface n g ℓ A N ΩN ∧
      IsCaccioppoliIsoperimetric n g ℓ A ΩM ∧
      IsCaccioppoliIsoperimetric n g ℓ A ΩN ∧
      Measurable w_stab ∧ (∀ᵐ x ∂volume, 0 < w_stab x) ∧
      (∀ Ω : Set (EuclideanSpace ℝ (Fin n)),
        MeasurableSet Ω → Bornology.IsBounded Ω →
        riemannianDeGiorgiPerimeter n g Ω ≤ ENNReal.ofReal ℓ →
        min (∫ x in symmDiff Ω ΩM, w_stab x ∂volume)
            (∫ x in symmDiff Ω ΩN, w_stab x ∂volume) ≤
          A - (riemannianVolume n g Ω).toReal) ∧
      (∀ P Ω : Set (EuclideanSpace ℝ (Fin n)),
        IsCompactEmbeddedHypersurface n P →
        IsBoundedComplementRegion n P Ω →
        riemannianHypersurfaceArea n g P ≤ ENNReal.ofReal ℓ →
        riemannianVolume n g Ω = ENNReal.ofReal A →
        (P = M ∧ Ω = ΩM) ∨ (P = N ∧ Ω = ΩN)) := by
  sorry

theorem dimension_two_isoperimetric_dichotomy :
    (∀ M N : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompactEmbeddedHypersurface 2 M → IsConnected M →
      IsCompactEmbeddedHypersurface 2 N → IsConnected N →
      Nonempty (M ≃ₜ N)) ∧
    ∃ (g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (M N ΩM ΩN : Set (EuclideanSpace ℝ (Fin 2))) (ℓ A : ℝ),
      IsSmoothRiemannianMetric 2 g ∧
      IsUniformlyEllipticMetric 2 g ∧
      IsFlatOutsideCompact 2 g ∧
      0 < ℓ ∧ 0 < A ∧
      IsConnected M ∧ Nonempty (M ≃ₜ unitSphere 1) ∧ ¬ IsConnected N ∧
      ¬ Nonempty (M ≃ₜ N) ∧
      HasUniqueBoundedComplementRegion 2 M ΩM ∧
      IsIsoperimetricHypersurface 2 g ℓ A M ΩM ∧
      IsIsoperimetricHypersurface 2 g ℓ A N ΩN ∧
      IsCaccioppoliIsoperimetric 2 g ℓ A ΩM ∧
      IsCaccioppoliIsoperimetric 2 g ℓ A ΩN ∧
      ∀ P Ω : Set (EuclideanSpace ℝ (Fin 2)),
        IsCompactEmbeddedHypersurface 2 P →
        IsBoundedComplementRegion 2 P Ω →
        riemannianHypersurfaceArea 2 g P ≤ ENNReal.ofReal ℓ →
        riemannianVolume 2 g Ω = ENNReal.ofReal A →
        (P = M ∧ Ω = ΩM) ∨ (P = N ∧ Ω = ΩN) := by
  sorry

theorem mathoverflow_477492 (n : ℕ) (hn : 2 ≤ n) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (M N ΩM ΩN : Set (EuclideanSpace ℝ (Fin n))) (ℓ A : ℝ),
      IsSmoothRiemannianMetric n g ∧
      IsUniformlyEllipticMetric n g ∧
      IsFlatOutsideCompact n g ∧
      0 < ℓ ∧ 0 < A ∧
      ¬ Nonempty (M ≃ₜ N) ∧
      IsIsoperimetricHypersurface n g ℓ A M ΩM ∧
      IsIsoperimetricHypersurface n g ℓ A N ΩN ∧
      IsCaccioppoliIsoperimetric n g ℓ A ΩM ∧
      IsCaccioppoliIsoperimetric n g ℓ A ΩN ∧
      (3 ≤ n → IsConnected M ∧ IsConnected N ∧
        HasUniqueBoundedComplementRegion n M ΩM ∧
        HasUniqueBoundedComplementRegion n N ΩN) ∧
      ∀ P Ω : Set (EuclideanSpace ℝ (Fin n)),
        IsCompactEmbeddedHypersurface n P →
        IsBoundedComplementRegion n P Ω →
        riemannianHypersurfaceArea n g P ≤ ENNReal.ofReal ℓ →
        riemannianVolume n g Ω = ENNReal.ofReal A →
        (P = M ∧ Ω = ΩM) ∨ (P = N ∧ Ω = ΩN) := by
  sorry

theorem connected_sphere_product_cominimizer_family (n : ℕ) (hn : 3 ≤ n) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (SigmaFam OmegaFam : Fin ((n + 1) / 2) → Set (EuclideanSpace ℝ (Fin n)))
      (A : ℝ) (SigmaVar OmegaVar : Fin ((n + 1) / 2) → ℝ → Set (EuclideanSpace ℝ (Fin n))),
      IsSmoothRiemannianMetric n g ∧
      IsUniformlyEllipticMetric n g ∧
      IsFlatOutsideCompact n g ∧
      0 < A ∧
      (∀ j : Fin ((n + 1) / 2),
        IsConnected (SigmaFam j) ∧
        HasUniqueBoundedComplementRegion n (SigmaFam j) (OmegaFam j) ∧
        IsIsoperimetricHypersurface n g 1 A (SigmaFam j) (OmegaFam j) ∧
        IsCaccioppoliIsoperimetric n g 1 A (OmegaFam j) ∧
        (j.1 = 0 → Nonempty (SigmaFam j ≃ₜ unitSphere (n - 1))) ∧
        (1 ≤ j.1 → Nonempty (SigmaFam j ≃ₜ unitSphere j.1 × unitSphere (n - 1 - j.1))) ∧
        SigmaVar j 1 = SigmaFam j ∧ OmegaVar j 1 = OmegaFam j ∧
        HasDerivAt (fun r =>
          (riemannianHypersurfaceArea n g (SigmaVar j r)).toReal -
            (8 / (7 * A)) * (riemannianVolume n g (OmegaVar j r)).toReal) 0 1 ∧
        ∀ r ∈ Icc (15 / 16 : ℝ) (17 / 16),
          2 * (r - 1) ^ 2 ≤
            ((riemannianHypersurfaceArea n g (SigmaVar j r)).toReal - 1) -
            (8 / (7 * A)) * ((riemannianVolume n g (OmegaVar j r)).toReal - A)) ∧
      (Pairwise fun j₁ j₂ : Fin ((n + 1) / 2) =>
        ¬ Nonempty (SigmaFam j₁ ≃ₜ SigmaFam j₂)) ∧
      ∀ P Ω : Set (EuclideanSpace ℝ (Fin n)),
        IsCompactEmbeddedHypersurface n P →
        IsBoundedComplementRegion n P Ω →
        riemannianHypersurfaceArea n g P ≤ ENNReal.ofReal 1 →
        (riemannianVolume n g Ω = ENNReal.ofReal A ↔
          ∃ j : Fin ((n + 1) / 2), P = SigmaFam j ∧ Ω = OmegaFam j) := by
  sorry

theorem arbitrary_multiplicity_cluster_cominimizers (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (ClusterFam RegionFam : Fin k → Set (EuclideanSpace ℝ (Fin n))) (A : ℝ),
      IsSmoothRiemannianMetric n g ∧
      IsUniformlyEllipticMetric n g ∧
      IsFlatOutsideCompact n g ∧
      0 < A ∧
      (∀ a : Fin k,
        IsIsoperimetricHypersurface n g 1 A (ClusterFam a) (RegionFam a) ∧
        IsCaccioppoliIsoperimetric n g 1 A (RegionFam a)) ∧
      (Pairwise fun a₁ a₂ : Fin k => ¬ Nonempty (ClusterFam a₁ ≃ₜ ClusterFam a₂)) ∧
      ∀ P Ω : Set (EuclideanSpace ℝ (Fin n)),
        IsCompactEmbeddedHypersurface n P →
        IsBoundedComplementRegion n P Ω →
        riemannianHypersurfaceArea n g P ≤ ENNReal.ofReal 1 →
        (riemannianVolume n g Ω = ENNReal.ofReal A ↔
          ∃ a : Fin k, P = ClusterFam a ∧ Ω = RegionFam a) := by
  sorry

end Mathoverflow477492

end
