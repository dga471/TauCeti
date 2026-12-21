/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.Prod
public import TauCeti.LinearAlgebra.Matrix.Hermitian.HyperbolicBasis
public import TauCeti.MeasureTheory.Measure.HermitianPlace.LocalDensity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Standard quadric disintegrations and ideal zeta box bounds

When a `TauCeti.HermitianPlace A` contains an element `c : A` with `star c * c = -1`, any finite
index type `κ` with `2 ≤ #κ` admits a hyperbolic change-of-basis matrix
`M : Matrix κ (SplitIndex 1 α) A` pulling back the standard hermitian form `1` on `A^κ` to
`TauCeti.splitGram 1 1` and preserving Haar measure `volume`. Pushing `P.quadricMeasure 1`
forward along `M` yields an s-finite kernel `l : ProbabilityTheory.Kernel (skewAdjoint A) (κ → A)`
that disintegrates `volume` along `(1 : Matrix κ κ A)`.

When `A` further carries a compact valuation-pair subring `R` of volume `1` satisfying the
self-duality hypotheses of `TauCeti.HermitianPlace.LocalDensity`, combining this disintegration
with `TauCeti.HermitianPlace.IsDisintegration.measure_residueClass_le_submoduleZeta` gives a
uniform ideal zeta bound `l β {y | ∀ i, u * y i ∈ R} ≤ ζ_R(m) · Δ(u)⁻¹ ^ r` for `#κ = r + 1` with
`2 * m + 1 ≤ r`.

## Main results

* `TauCeti.HermitianPlace.splitIndexEquivFinTwo`: reindexing `SplitIndex 1 α ≃ Fin 2 ⊕ α`
  with its `@[simp]` evaluation lemmas.
* `TauCeti.HermitianPlace.quadricKernel`: the quadric measures `P.quadricMeasure T` packaged as an
  s-finite `ProbabilityTheory.Kernel (skewAdjoint A) (SplitIndex 1 ι → A)`.
* `TauCeti.HermitianPlace.isDisintegration_of_hyperbolicBasis`: pushing `P.quadricKernel 1`
  forward along the hyperbolic basis disintegrates `volume` along `(1 : Matrix κ κ A)`.
* `TauCeti.HermitianPlace.exists_kernel_isDisintegration_one_le`: existence of an s-finite kernel
  disintegrating `volume` along `(1 : Matrix κ κ A)` with the uniform ideal zeta bound on
  `{y | ∀ i, u * y i ∈ R}`.

## References

* Adapted from `New.Floors.IntegralPlace.isDisintegration_of_hyperbolic_basis` and
  `New.Floors.IntegralPlace.exists_kernel_isDisintegration_le` in
  `grh/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean` of
  [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.HermitianPlace

/-- Reindexing equivalence between `SplitIndex 1 α` (the index type of
`TauCeti.HermitianPlace.quadricMeasure`) and `Fin 2 ⊕ α` (the index type of
`Equiv.hyperbolicBasis`). -/
def splitIndexEquivFinTwo (α : Type*) : SplitIndex 1 α ≃ Fin 2 ⊕ α where
  toFun
    | .inl _ => .inl 0
    | .inr (.inl a) => .inr a
    | .inr (.inr _) => .inl 1
  invFun
    | .inl ⟨0, _⟩ => .inl 0
    | .inl ⟨1, _⟩ => .inr (.inr 0)
    | .inr a => .inr (.inl a)
  left_inv
    | .inl ⟨0, _⟩ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr ⟨0, _⟩) => rfl
  right_inv
    | .inl ⟨0, _⟩ => rfl
    | .inl ⟨1, _⟩ => rfl
    | .inr _ => rfl

@[simp]
theorem splitIndexEquivFinTwo_inl (α : Type*) (a : Fin 1) :
    splitIndexEquivFinTwo α (.inl a) = .inl 0 := (rfl)

@[simp]
theorem splitIndexEquivFinTwo_inr_inl (α : Type*) (a : α) :
    splitIndexEquivFinTwo α (.inr (.inl a)) = .inr a := (rfl)

@[simp]
theorem splitIndexEquivFinTwo_inr_inr (α : Type*) (a : Fin 1) :
    splitIndexEquivFinTwo α (.inr (.inr a)) = .inl 1 := (rfl)

@[simp]
theorem splitIndexEquivFinTwo_symm_inl_zero (α : Type*) :
    (splitIndexEquivFinTwo α).symm (.inl 0) = .inl 0 := (rfl)

@[simp]
theorem splitIndexEquivFinTwo_symm_inl_one (α : Type*) :
    (splitIndexEquivFinTwo α).symm (.inl 1) = .inr (.inr 0) := (rfl)

@[simp]
theorem splitIndexEquivFinTwo_symm_inr (α : Type*) (a : α) :
    (splitIndexEquivFinTwo α).symm (.inr a) = .inr (.inl a) := (rfl)

/-- Under `splitIndexEquivFinTwo α`, the block matrix `fromBlocks !![0, 1; 1, 0] 0 0 1` pulls
back to `splitGram 1 (1 : Matrix α α A)`. -/
private theorem submatrix_fromBlocks_hyperbolic_eq_splitGram {A α : Type*} [Zero A] [One A]
    [DecidableEq α] :
    (fromBlocks !![(0 : A), 1; 1, 0] 0 0 (1 : Matrix α α A)).submatrix
      (splitIndexEquivFinTwo α) (splitIndexEquivFinTwo α) = splitGram 1 (1 : Matrix α α A) := by
  ext i j
  rcases i with ⟨i, hi⟩ | a | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | b | ⟨j, hj⟩
  all_goals
    try (interval_cases i)
    try (interval_cases j)
  all_goals simp [splitIndexEquivFinTwo, splitGram, Matrix.fromBlocks]

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A)

section QuadricKernel

variable [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A]

/-- The quadric measures `P.quadricMeasure T` packaged as a
`ProbabilityTheory.Kernel (skewAdjoint A) (SplitIndex 1 ι → A)`. -/
noncomputable def quadricKernel {ι : Type*} [Fintype ι] (T : Matrix ι ι A) :
    Kernel (skewAdjoint A) (SplitIndex 1 ι → A) :=
  (Kernel.id.prod (Kernel.const (skewAdjoint A)
      ((volume : Measure A).prod ((volume : Measure (ι → A)).prod P.ν)))).map
    (fun p : skewAdjoint A × (A × (ι → A) × skewAdjoint A) ↦ P.quadricChart T p.1 p.2)

@[simp]
theorem quadricKernel_apply {ι : Type*} [Fintype ι] (T : Matrix ι ι A) (β : skewAdjoint A) :
    P.quadricKernel T β = P.quadricMeasure T β := by
  have := P.isAddHaarMeasure_volume
  have := P.sigmaFinite_volume
  have := polishSpace_of_weaklyLocallyCompactSpace A
  have hmeas : Measurable (fun p : skewAdjoint A × (A × (ι → A) × skewAdjoint A) ↦
      P.quadricChart T p.1 p.2) := P.measurable_quadricChart_uncurry T
  rw [quadricKernel, Kernel.map_apply _ hmeas, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, P.quadricMeasure_def, Measure.dirac_prod,
    Measure.map_map hmeas measurable_prodMk_left]
  exact Eq.refl _

instance isSFiniteKernel_quadricKernel {ι : Type*} [Fintype ι] (T : Matrix ι ι A) :
    IsSFiniteKernel (P.quadricKernel T) := by
  have := P.isAddHaarMeasure_volume
  have : SFinite ((volume : Measure A).prod ((volume : Measure (ι → A)).prod P.ν)) := inferInstance
  unfold quadricKernel
  infer_instance

end QuadricKernel

section HyperbolicDisintegration

variable [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A]

/-- **Standard quadric disintegration via a hyperbolic basis.** Given `c : A` with
`star c * c = -1` and an equivalence `e : κ ≃ Fin 2 ⊕ α`, the matrix
`M := (Equiv.hyperbolicBasis e c P.τ).submatrix id (splitIndexEquivFinTwo α)` pushes
`P.quadricKernel 1` forward to an s-finite kernel disintegrating `volume` along
`(1 : Matrix κ κ A)`. -/
theorem isDisintegration_of_hyperbolicBasis {κ α : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype α] [DecidableEq α] (e : κ ≃ Fin 2 ⊕ α) {c : A} (hc : star c * c = -1) :
    let M : Matrix κ (SplitIndex 1 α) A :=
      (Equiv.hyperbolicBasis e c P.τ).submatrix id (splitIndexEquivFinTwo α)
    P.IsDisintegration (1 : Matrix κ κ A) volume
      ((P.quadricKernel (1 : Matrix α α A)).map M.mulVec) := by
  intro M
  have := P.isAddHaarMeasure_volume
  -- Pullback of the identity hermitian form `1` along `M` is `splitGram 1 1`.
  have hM_gram : Mᴴ * (1 : Matrix κ κ A) * M = splitGram 1 (1 : Matrix α α A) := by
    rw [Matrix.mul_one]
    calc Mᴴ * M
        = ((Equiv.hyperbolicBasis e c P.τ)ᴴ * Equiv.hyperbolicBasis e c P.τ).submatrix
            (splitIndexEquivFinTwo α) (splitIndexEquivFinTwo α) := by
          ext i j
          simp [M, Matrix.mul_apply]
      _ = splitGram 1 (1 : Matrix α α A) := by
          rw [Equiv.conjTranspose_mul_hyperbolicBasis e hc P.τ_add_star,
            submatrix_fromBlocks_hyperbolic_eq_splitGram]
  -- `M` reindexed to a square matrix `N` on `Fin 2 ⊕ α`.
  set N : Matrix (Fin 2 ⊕ α) (Fin 2 ⊕ α) A :=
    fromBlocks (TauCeti.hyperbolicBasisFinTwo c P.τ) 0 0 (1 : Matrix α α A)
  have hN_det : N.det = (TauCeti.hyperbolicBasisFinTwo c P.τ).det := by
    simp [N]
  have hN_unit : IsUnit N.det := by
    rw [hN_det]
    exact TauCeti.isUnit_det_hyperbolicBasisFinTwo hc P.τ_add_star
  obtain ⟨u, hu⟩ := hN_unit
  -- `distribHaarChar A u = 1` because `u = -c` with `star c * c = -1`.
  have hu_char : distribHaarChar A u = 1 := by
    have hdet_eq : (u : A) = -c := by
      rw [hu, hN_det, TauCeti.det_hyperbolicBasisFinTwo P.τ_add_star]
    have hsq : distribHaarChar A u ^ 2 = 1 := by
      calc distribHaarChar A u ^ 2
          = distribHaarChar A (star u) * distribHaarChar A u := by
            rw [sq, MeasureTheory.distribHaarChar_star]
        _ = distribHaarChar A (star u * u) := (map_mul _ _ _).symm
        _ = distribHaarChar A (-1 : Aˣ) := by
            congr 1; exact Units.ext (by simp [hdet_eq, hc])
        _ = 1 := by simp
    exact (pow_eq_one_iff_of_nonneg (zero_le (a := distribHaarChar A u)) two_ne_zero).mp hsq
  -- Construct left inverse `L` of `M` from `N⁻¹`.
  let Ninv : Matrix (Fin 2 ⊕ α) (Fin 2 ⊕ α) A := N⁻¹
  have hN_inv : Ninv * N = 1 := Matrix.nonsing_inv_mul N (by rw [← hu]; exact u.isUnit)
  let L : Matrix (SplitIndex 1 α) κ A := Ninv.submatrix (splitIndexEquivFinTwo α) e
  have hM_eq : M = N.submatrix e (splitIndexEquivFinTwo α) := by
    ext k j
    simp [M, N, Equiv.hyperbolicBasis_apply]
  have hLM : L * M = 1 := by
    rw [hM_eq]
    have hmul : L * N.submatrix e (splitIndexEquivFinTwo α) =
        (Ninv * N).submatrix (splitIndexEquivFinTwo α) (splitIndexEquivFinTwo α) :=
      Matrix.submatrix_mul_equiv Ninv N (splitIndexEquivFinTwo α) e (splitIndexEquivFinTwo α)
    rw [hmul, hN_inv]
    ext i j
    simp [Matrix.one_apply]
  -- `M.mulVec` preserves `volume` because `N` has `distribHaarChar A u = 1`.
  have hM_vol : (volume : Measure (SplitIndex 1 α → A)).map M.mulVec = volume := by
    let Φ₁ := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ⊕ α ↦ A) (splitIndexEquivFinTwo α)
    let Φ₂ := MeasurableEquiv.piCongrLeft (fun _ : κ ↦ A) e.symm
    have hΦ₁ : MeasurePreserving Φ₁ :=
      measurePreserving_piCongrLeft (fun _ ↦ volume) (splitIndexEquivFinTwo α)
    have hΦ₂ : MeasurePreserving Φ₂ :=
      measurePreserving_piCongrLeft (fun _ ↦ volume) e.symm
    have hcomp : M.mulVec = Φ₂ ∘ N.mulVec ∘ Φ₁ := by
      ext v k
      simp [M, N, Φ₁, Φ₂, Equiv.hyperbolicBasis_apply, Matrix.mulVec, dotProduct,
        MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
        ← (splitIndexEquivFinTwo α).sum_comp]
    have hN_vol : (volume : Measure (Fin 2 ⊕ α → A)).map N.mulVec = volume := by
      rw [P.map_mulVec_volume N u hu.symm, hu_char, inv_one, one_smul]
    have hN_meas : Measurable N.mulVec := (continuous_const.matrix_mulVec continuous_id).measurable
    rw [hcomp, ← Measure.map_map Φ₂.measurable (hN_meas.comp Φ₁.measurable),
      ← Measure.map_map hN_meas Φ₁.measurable, hΦ₁.map_eq, hN_vol, hΦ₂.map_eq]
  -- Apply `IsDisintegration.map` to `P.isDisintegration_quadricMeasure`.
  have hbase := P.isDisintegration_quadricMeasure (ι := α) Matrix.isHermitian_one
  have hmapped := IsDisintegration.map P hbase hM_gram hLM
  rw [hM_vol] at hmapped
  have hM_meas : Measurable M.mulVec := (continuous_const.matrix_mulVec continuous_id).measurable
  have hker_eq : (⇑((P.quadricKernel (1 : Matrix α α A)).map M.mulVec) :
      skewAdjoint A → Measure (κ → A)) =
      fun β ↦ (P.quadricMeasure (1 : Matrix α α A) β).map M.mulVec := by
    ext β s _
    rw [Kernel.map_apply _ hM_meas, P.quadricKernel_apply]
  rw [hker_eq]
  exact hmapped

/-- **Existence of an s-finite disintegration kernel for `x* x` with ideal zeta box bound.**
If `A` has an element `c` with `star c * c = -1`, `R` is a compact valuation-pair subring of
volume `1` satisfying the self-duality hypotheses of `TauCeti.HermitianPlace.LocalDensity`, and
`#κ = r + 1` with `2 * m + 1 ≤ r`, then there exists an s-finite kernel
`l : Kernel (skewAdjoint A) (κ → A)` disintegrating `volume` along `(1 : Matrix κ κ A)` such that
`l β {y | ∀ i, u * y i ∈ R} ≤ ζ_R(m) · Δ(u)⁻¹ ^ r` for every skew `β` and unit `u : Aˣ`. -/
theorem exists_kernel_isDisintegration_one_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (R : Subring A) (hRv : R.IsValuationPair)
    (hR : IsCompact (R : Set A)) (hμ : volume (R : Set A) = 1)
    (hRstar : ∀ r ∈ R, star r ∈ R)
    (hτR : P.τ ∈ R) (hδR : (P.δ : A) ∈ R) (hδinvR : (↑P.δ⁻¹ : A) ∈ R)
    (hψstar : ∀ z, P.ψ (z + star z) = 1) (hψR : ∀ r ∈ R, P.ψ r = 1)
    (hdual : ∀ a, (∀ r ∈ R, P.ψ (a * r) = 1) → a ∈ R)
    {c : A} (hc : star c * c = -1)
    {m r : ℕ} (hκ : Fintype.card κ = r + 1) (hm : 2 * m + 1 ≤ r) :
    ∃ l : Kernel (skewAdjoint A) (κ → A), IsSFiniteKernel l ∧
      P.IsDisintegration (1 : Matrix κ κ A) volume l ∧
      ∀ (β : skewAdjoint A) (u : Aˣ),
        l β {y : κ → A | ∀ i : κ, (u : A) * y i ∈ R} ≤
          Module.submoduleZeta R R m * (distribHaarChar A u : ℝ≥0∞)⁻¹ ^ r := by
  have h2 : 2 ≤ Fintype.card κ := by omega
  have hcard : Fintype.card κ = Fintype.card (Fin 2 ⊕ Fin (Fintype.card κ - 2)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' h2]
  let e : κ ≃ Fin 2 ⊕ Fin (Fintype.card κ - 2) := Fintype.equivOfCardEq hcard
  let M : Matrix κ (SplitIndex 1 (Fin (Fintype.card κ - 2))) A :=
    (Equiv.hyperbolicBasis e c P.τ).submatrix id (splitIndexEquivFinTwo _)
  let l : Kernel (skewAdjoint A) (κ → A) :=
    (P.quadricKernel (1 : Matrix (Fin (Fintype.card κ - 2)) _ A)).map M.mulVec
  have hl_dis : P.IsDisintegration (1 : Matrix κ κ A) volume l :=
    P.isDisintegration_of_hyperbolicBasis e hc
  refine ⟨l, inferInstance, hl_dis, fun β u ↦ ?_⟩
  have hset : {y : κ → A | ∀ i : κ, (u : A) * y i ∈ R} = R.residueClass u⁻¹ 0 := by
    ext y
    simp [Subring.mem_residueClass]
  rw [hset]
  have hm' : 2 * m + 1 ≤ Fintype.card κ := by omega
  have hbound := hl_dis.measure_residueClass_le_submoduleZeta R hRv hR hμ hRstar hτR hδR hδinvR
    hψstar hψR hdual Matrix.isHermitian_one (K := 1)
    (fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h, R.one_mem, R.zero_mem])
    (Matrix.mul_one 1) u⁻¹ 0 β hm'
  refine hbound.trans_eq ?_
  congr 1
  have hΔ : (distribHaarChar A u : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 distribHaarChar_pos.ne'
  rw [hκ, map_inv, ENNReal.coe_inv distribHaarChar_pos.ne', inv_inv, pow_succ', ← mul_assoc,
    ENNReal.mul_inv_cancel hΔ ENNReal.coe_ne_top, one_mul]

end HyperbolicDisintegration

end TauCeti.HermitianPlace
