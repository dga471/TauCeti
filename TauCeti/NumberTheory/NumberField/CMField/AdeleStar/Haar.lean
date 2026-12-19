/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Matrix.SelfAdjoint
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# Conjugation scaling of Haar measure on self-adjoint adelic matrices

Let `E` be a CM field, `𝔸[E]` its ring of adeles with componentwise complex conjugation as
`star`, and `n` a finite index type. For any invertible adelic matrix `a ∈ GL_n(𝔸[E])` and any
additive Haar measure `μ` on `selfAdjoint (Matrix n n 𝔸[E])`, congruence `b ↦ a b aᴴ` scales
`μ` by the `#n`-th power of the idele norm of `det a`: pushing `μ` forward along `b ↦ a b aᴴ`
multiplies it by `(|det a| ^ #n)⁻¹`.

For `n = Unit` (`1 × 1` self-adjoint adelic matrices, which parametrise the centre of the
unipotent radical of the stabiliser of an isotropic line in an adelic unitary group), the
factor is `|det a|⁻¹`.

## Main results

* `NumberField.IsCMField.instStarRingAdeleRing`: componentwise complex conjugation on `𝔸[E]`.
* `MeasureTheory.Measure.map_conjugate_selfAdjoint_adeleRing`: pushing an additive Haar
  measure on `selfAdjoint (Matrix n n 𝔸[E])` forward along `b ↦ a b aᴴ` multiplies it by
  `((ideleNorm (det a) : ℝ≥0) ^ #n)⁻¹`.
* `MeasureTheory.integral_comp_conjugate_selfAdjoint_adeleRing`: the corresponding change of
  variables for Bochner integrals.

## Provenance

Adapts `New.Exchange.map_conjugate_selfAdjoint` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of [ShortProof]
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalised from `Unit × Unit` to `n × n` matrices
and without requiring Weil data or a chosen CM type.
-/

public noncomputable section

open Matrix MeasureTheory Measure NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing NNReal

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- Componentwise complex conjugation on the adele ring `𝔸[E] = E_∞ × 𝔸ᶠ[E]` of a CM field. -/
instance instStarRingAdeleRing : StarRing 𝔸[E] :=
  inferInstanceAs (StarRing (InfiniteAdeleRing E × 𝔸ᶠ[E]))

instance : ContinuousStar 𝔸[E] :=
  inferInstanceAs (ContinuousStar (InfiniteAdeleRing E × 𝔸ᶠ[E]))

@[simp]
theorem star_adeleRing_fst (x : 𝔸[E]) : (star x).1 = star x.1 :=
  rfl

@[simp]
theorem star_adeleRing_snd (x : 𝔸[E]) : (star x).2 = star x.2 :=
  rfl

end NumberField.IsCMField

namespace MeasureTheory

section AdelicSelfAdjoint

variable {E n : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]

omit [IsCMField E] [Fintype n] [DecidableEq n] in
private theorem isUnit_two_adeleRing : IsUnit (2 : 𝔸[E]) := by
  simpa only [map_ofNat] using (IsUnit.mk0 (2 : E) two_ne_zero).map (algebraMap E 𝔸[E])

omit [Fintype n] [DecidableEq n] in
private theorem exists_unit_star_eq_neg_adeleRing :
    ∃ j : (𝔸[E])ˣ, star (j : 𝔸[E]) = -(j : 𝔸[E]) := by
  obtain ⟨z, hz⟩ := TauCeti.NumberField.IsCMField.exists_star_ne_self E
  let j₀ : Eˣ := Units.mk0 (z - star z) (sub_ne_zero.mpr hz.symm)
  refine ⟨Units.map (algebraMap E 𝔸[E]).toMonoidHom j₀, ?_⟩
  have hj₀ : star (j₀ : E) = -(j₀ : E) := by simp [j₀]
  change star (algebraMap E 𝔸[E] j₀) = -algebraMap E 𝔸[E] j₀
  refine Prod.ext ?_ ?_
  · rw [star_adeleRing_fst, Prod.fst_neg]
    change star (algebraMap E (InfiniteAdeleRing E) j₀) =
      -algebraMap E (InfiniteAdeleRing E) j₀
    rw [← infiniteAdeleConj_apply, infiniteAdeleConj_algebraMap,
      ← NumberField.IsCMField.star_eq_complexConj, hj₀, map_neg]
  · rw [star_adeleRing_snd, Prod.snd_neg]
    change star (algebraMap E 𝔸ᶠ[E] j₀) = -algebraMap E 𝔸ᶠ[E] j₀
    rw [← finiteAdeleConj_apply, finiteAdeleConj_algebraMap,
      ← NumberField.IsCMField.star_eq_complexConj, hj₀, map_neg]

omit [Fintype n] [DecidableEq n] in
local instance [Finite n] (μ : Measure (selfAdjoint (Matrix n n 𝔸[E])))
    [μ.IsAddHaarMeasure] : μ.Regular := by
  have : LocallyCompactSpace (Matrix n n 𝔸[E]) := Pi.locallyCompactSpace_of_finite
  have hcl : IsClosed (selfAdjoint (Matrix n n 𝔸[E]) : Set (Matrix n n 𝔸[E])) :=
    isClosed_eq continuous_star continuous_id
  have : LocallyCompactSpace (selfAdjoint (Matrix n n 𝔸[E])) := hcl.locallyCompactSpace
  obtain ⟨L⟩ : Nonempty (TopologicalSpace.PositiveCompacts (selfAdjoint (Matrix n n 𝔸[E]))) :=
    inferInstance
  exact Measure.regular_of_isAddLeftInvariant L.isCompact
    L.interior_nonempty L.isCompact.measure_ne_top

/-- Pushing an additive Haar measure on `selfAdjoint (Matrix n n 𝔸[E])` forward along
congruence `b ↦ a b aᴴ` divides it by `|det a| ^ #n`, independently of the normalization of
Haar measure. -/
theorem Measure.map_conjugate_selfAdjoint_adeleRing
    (μ : Measure (selfAdjoint (Matrix n n 𝔸[E]))) [μ.IsAddHaarMeasure] (a : GL n 𝔸[E]) :
    μ.map (fun b : selfAdjoint (Matrix n n 𝔸[E]) ↦
        (⟨(a : Matrix n n 𝔸[E]) * b.val * (a : Matrix n n 𝔸[E])ᴴ,
          conjugate_mem_selfAdjoint (a : Matrix n n 𝔸[E]) b⟩ :
          selfAdjoint (Matrix n n 𝔸[E]))) =
      (((TauCeti.GlobalNumberFields.ideleNorm (GeneralLinearGroup.det a) : ℝ≥0) ^
        Fintype.card n)⁻¹) • μ := by
  simpa only [GeneralLinearGroup.distribHaarChar_pi_adeleRing] using
    Measure.map_conjugate_selfAdjoint_matrix μ isUnit_two_adeleRing
      exists_unit_star_eq_neg_adeleRing a

/-- Change of variables for Bochner integrals on `selfAdjoint (Matrix n n 𝔸[E])` along
congruence `b ↦ a b aᴴ`: `∫ f(a b aᴴ) dμ(b) = (|det a| ^ #n)⁻¹ ∫ f dμ`. -/
theorem integral_comp_conjugate_selfAdjoint_adeleRing
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure (selfAdjoint (Matrix n n 𝔸[E]))) [μ.IsAddHaarMeasure] (a : GL n 𝔸[E])
    (f : selfAdjoint (Matrix n n 𝔸[E]) → F) :
    ∫ b, f ⟨(a : Matrix n n 𝔸[E]) * b.val * (a : Matrix n n 𝔸[E])ᴴ,
        conjugate_mem_selfAdjoint (a : Matrix n n 𝔸[E]) b⟩ ∂μ =
      ((((TauCeti.GlobalNumberFields.ideleNorm (GeneralLinearGroup.det a) : ℝ≥0) ^
        Fintype.card n : ℝ≥0) : ℝ)⁻¹) • ∫ b, f b ∂μ := by
  simpa only [GeneralLinearGroup.distribHaarChar_pi_adeleRing] using
    integral_comp_conjugate_selfAdjoint_matrix μ isUnit_two_adeleRing
      exists_unit_star_eq_neg_adeleRing a f

end AdelicSelfAdjoint

end MeasureTheory
