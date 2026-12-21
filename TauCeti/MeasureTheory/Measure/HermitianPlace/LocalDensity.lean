/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import TauCeti.Analysis.Fourier.ClassGaussSum
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Disintegration
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.AddChar
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.MeasureTheory.Measure.Haar.ResidueClass
import TauCeti.Topology.Algebra.Star.SkewAdjoint
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# Local densities by Fourier inversion and ideal zeta bounds

At a `TauCeti.HermitianPlace A` equipped with a compact subring `R` of volume `1` that is stable
under the involution, contains `τ`, `δ`, and `δ⁻¹`, and is self-dual for the additive character
`ψ`, local densities of a hermitian form `J` are recovered from Fourier inversion over the skew
frequencies `b ∈ skewAdjoint A`:

1. Integrating `x ↦ f x * ψ(τ b (x* J x - δ⁻¹ t))` first over the compact open frequency subgroup
   `{b | y * star y * b ∈ R}` yields the frequency volume times the integral of `f` over the thin
   slab `{x | (y * star y)⁻¹ * (quadricIndex (x* J x) - t) ∈ R}` around the quadric
   `x* J x = δ⁻¹ t`.
2. Along a disintegration `l` of `volume` along `J`, the slab integral equals the average of
   `β ↦ ∫⁻ x, f x ∂l β` over a shrinking neighbourhood of `t`; letting `y → 0` through a sequence of
   units recovers `∫⁻ x, f x ∂l t` by continuity of the fibre integrals.
3. Specialising to the indicator of a residue class `x₀ + g R^ι` identifies the frequency integral
   of the class Gauss sum `Subring.classGaussSum` with `l t (x₀ + g R^ι)` and bounds
   `l t (x₀ + g R^ι)` by the `L¹` norm of the class Gauss sums.
4. Combining with `Subring.lintegral_enorm_classGaussSum_le_submoduleZeta` yields ideal zeta bounds
   for `l t (x₀ + g R^ι)` and for `1 + ‖(l t R^ι).toReal - 1‖ₑ` when `t` is integral.

## Main results

* `TauCeti.HermitianPlace.ν_skewAdjoint_inter_eq_one`: `P.ν {b : skewAdjoint A | (b : A) ∈ R} = 1`.
* `TauCeti.HermitianPlace.ν_preimage_mul_star_self`: scaling law for `P.ν` under preimage by
  `y * star y`.
* `TauCeti.HermitianPlace.ψ_mul_eq_ψ_τ_mul_sub_star`: self-adjoint phase splitting
  `P.ψ (v * r) = P.ψ (P.τ * (r - star r) * v)`.
* `TauCeti.HermitianPlace.setIntegral_ψ_mul_selfAdjoint_eq_ite`: character orthogonality over
  `{b | y * star y * b ∈ R}` for a fixed self-adjoint `q`.
* `TauCeti.HermitianPlace.setIntegral_mul_ψ_eq_slab`: orthogonality over the compact open
  frequency subgroup `{b | y * star y * b ∈ R}` produces the slab integral around `x* J x = δ⁻¹ t`.
* `TauCeti.HermitianPlace.IsDisintegration.setLIntegral_quadricIndex_mem`: disintegration of a
  slab integral over `{x | P.quadricIndex (x* J x) ∈ S}`.
* `TauCeti.HermitianPlace.IsDisintegration.integral_skewMeasure_eq_toReal_lintegral`: Fourier
  inversion for local densities of compactly supported continuous functions `f ≥ 0`.
* `TauCeti.HermitianPlace.IsDisintegration.enorm_localDensity_le`: unconditional upper bound on the
  extended norm of the frequency integral by `∫⁻ x, f x ∂l t`.
* `TauCeti.HermitianPlace.IsDisintegration.integral_classGaussSum`: Fourier inversion for the
  measure of a residue class `x₀ + g R^ι`.
* `TauCeti.HermitianPlace.IsDisintegration.measure_residueClass_le_lintegral`: unconditional upper
  bound `l t (x₀ + g R^ι) ≤ ∫⁻ b, ‖classGaussSum ... b‖ₑ ∂P.ν`.
* `TauCeti.HermitianPlace.IsDisintegration.measure_residueClass_le_submoduleZeta`: ideal zeta bound
  `l t (x₀ + g R^ι) ≤ ζ_R(m) · Δ(g)⁻¹ · Δ(g)^#ι`.
* `TauCeti.HermitianPlace.IsDisintegration.one_add_enorm_measure_intVectors_sub_one_le`:
  `1 + ‖(l t (R.residueClass 1 0)).toReal - 1‖ₑ ≤ ζ_R(m)` for integral skew `t`.

## References

* Adapted from `New.Floors.IntegralPlace.setIntegral_eq_slab`,
  `New.Floors.Place.IsDisintegration.setLIntegral_slab`,
  `New.Floors.IntegralPlace.integral_skewMeasure_eq_toReal_lintegral`,
  `New.Floors.IntegralPlace.enorm_localDensity_le`,
  `New.Floors.IntegralPlace.integral_classGaussSum`,
  `New.Floors.IntegralPlace.measure_residueClass_le_lintegral`,
  `New.Floors.IntegralPlace.measure_residueClass_le_idealZeta`, and
  `New.Floors.IntegralPlace.one_add_enorm_measure_intVectors_sub_one_le` in
  `grh/src/Lib/SiegelWeil/OneVector/{FinitePlaceDensity,ClassGaussSums,SemilocalDensityBounds}.lean`
  of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal Pointwise CompactlySupported

namespace TauCeti.HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A]

section IntegralSubring

variable (P : HermitianPlace A) [ContinuousStar A] [T2Space A] [SecondCountableTopology A]
  [BorelSpace A]

/-- If `R` is stable under `star`, contains `P.τ`, `P.δ`, and `P.δ⁻¹`, and has `volume R = 1`,
then the skew elements in `R` have `P.ν`-measure `1`. -/
theorem ν_skewAdjoint_inter_eq_one (R : Subring A) (hμ : volume (R : Set A) = 1)
    (hRstar : ∀ r ∈ R, star r ∈ R) (hτR : P.τ ∈ R) (hδR : (P.δ : A) ∈ R)
    (hδinvR : (↑P.δ⁻¹ : A) ∈ R) :
    P.ν {b : skewAdjoint A | (b : A) ∈ R} = 1 := by
  have := P.isAddHaarMeasure_volume
  set S : Set (skewAdjoint A) := {b : skewAdjoint A | (b : A) ∈ R}
  have hpre : P.skewSplitEquiv ⁻¹' (R : Set A) = S ×ˢ S := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, SetLike.mem_coe, skewSplitEquiv_apply, Set.mem_prod,
      Set.mem_ofPred_eq, S]
    refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ R.add_mem (R.mul_mem (R.mul_mem hτR hδinvR) ha) hb⟩
    have hsum : (P.τ * ↑P.δ⁻¹ * (a : A) + (b : A)) +
        star (P.τ * ↑P.δ⁻¹ * (a : A) + (b : A)) = ↑P.δ⁻¹ * (a : A) := by
      have ha' := skewAdjoint.mem_iff.mp a.property
      have hb' := skewAdjoint.mem_iff.mp b.property
      rw [star_add, star_mul', star_mul', ha', hb', P.star_δ_inv, P.star_τ]
      ring
    have hδa : ↑P.δ⁻¹ * (a : A) ∈ R := by
      rw [← hsum]
      exact R.add_mem h (hRstar _ h)
    have ha : (a : A) ∈ R := by
      have := R.mul_mem hδR hδa
      rwa [← mul_assoc, Units.mul_inv, one_mul] at this
    have hb : (b : A) ∈ R := by
      have := R.sub_mem h (R.mul_mem (R.mul_mem hτR hδinvR) ha)
      rwa [add_sub_cancel_left] at this
    exact ⟨ha, hb⟩
  have hsq : P.ν S ^ 2 = 1 := by
    have hmap : volume (R : Set A) = (P.ν.prod P.ν) (P.skewSplitEquiv ⁻¹' (R : Set A)) := by
      rw [← P.measurePreserving_skewSplitEquiv.map_eq]
      exact P.skewSplitEquiv.toHomeomorph.measurableEmbedding.map_apply (P.ν.prod P.ν) (R : Set A)
    rw [sq, ← Measure.prod_prod, ← hpre, ← hmap, hμ]
  exact (ENNReal.pow_right_strictMono two_ne_zero).injective (by simpa using hsq)

/-- Scaling a set of skew elements by `y * star y` multiplies its `P.ν`-measure by
`(distribHaarChar A y)⁻¹`. -/
theorem ν_preimage_mul_star_self (y : Aˣ) {S : Set (skewAdjoint A)} (hS : MeasurableSet S) :
    P.ν {b : skewAdjoint A | (IsSelfAdjoint.mul_star_self (y : A)).mulSkewAdjoint b ∈ S} =
      (distribHaarChar A y : ℝ≥0∞)⁻¹ * P.ν S := by
  have hchar : (distribHaarChar A (y * star y) : ℝ≥0∞) ^ (-(1 / 2 : ℝ)) =
      (distribHaarChar A y : ℝ≥0∞)⁻¹ := by
    have hmul : (distribHaarChar A (y * star y) : ℝ≥0∞) = (distribHaarChar A y : ℝ≥0∞) ^ 2 := by
      rw [map_mul, MeasureTheory.distribHaarChar_star, ENNReal.coe_mul, sq]
    rw [hmul, ← ENNReal.rpow_natCast_mul]
    norm_num
    exact ENNReal.rpow_neg_one _
  have hmeas : Measurable (IsSelfAdjoint.mul_star_self (y : A)).mulSkewAdjoint :=
    (continuous_induced_rng.mpr (by
      have hc : Continuous fun b : skewAdjoint A ↦ (y : A) * star (y : A) * (b : A) := by fun_prop
      simpa only [Function.comp_def, IsSelfAdjoint.coe_mulSkewAdjoint] using hc)).measurable
  have hmap := P.map_mul_ν (y * star y) (IsSelfAdjoint.mul_star_self (y : A))
  have happ := congrFun (congrArg DFunLike.coe hmap) S
  rw [Measure.map_apply hmeas hS, smul_apply, smul_eq_mul, hchar] at happ
  exact happ

omit [ContinuousStar A] [T2Space A] [SecondCountableTopology A] [BorelSpace A] in
/-- For any self-adjoint `v`, `P.ψ (v * r) = P.ψ (P.τ * (r - star r) * v)` when
`∀ z, P.ψ (z + star z) = 1`. -/
theorem ψ_mul_eq_ψ_τ_mul_sub_star (hψstar : ∀ z, P.ψ (z + star z) = 1)
    {v : A} (hv : star v = v) (r : A) :
    P.ψ (v * r) = P.ψ (P.τ * (r - star r) * v) := by
  have hsplit : v * r = P.τ * (r - star r) * v + (P.τ * star r * v + star (P.τ * star r * v)) := by
    rw [star_mul', star_mul', star_star, hv, P.star_τ]
    ring
  rw [hsplit, AddChar.map_add_eq_mul, hψstar, mul_one]

omit [ContinuousStar A] [SecondCountableTopology A] in
/-- Character orthogonality over the compact frequency subgroup
`H = {b : skewAdjoint A | y * star y * b ∈ R}`: for a self-adjoint `q`, the integral of
`b ↦ P.ψ (P.τ * b * (q - δ⁻¹ t))` over `H` equals `P.ν.real H` if
`(y * star y)⁻¹ * (P.quadricIndex q - t) ∈ R`, and `0` otherwise. -/
theorem setIntegral_ψ_mul_selfAdjoint_eq_ite (R : Subring A)
    (hR : IsCompact (R : Set A)) (hRstar : ∀ r ∈ R, star r ∈ R)
    (hτR : P.τ ∈ R) (hδR : (P.δ : A) ∈ R) (hδinvR : (↑P.δ⁻¹ : A) ∈ R)
    (hψstar : ∀ z, P.ψ (z + star z) = 1) (hψR : ∀ r ∈ R, P.ψ r = 1)
    (hdual : ∀ a, (∀ r ∈ R, P.ψ (a * r) = 1) → a ∈ R)
    {q : A} (hq_sa : IsSelfAdjoint q) (t : skewAdjoint A) (y : Aˣ)
    [Decidable ((↑(y * star y)⁻¹ : A) * ((P.quadricIndex q - t : skewAdjoint A) : A) ∈ R)] :
    ∫ b in {b : skewAdjoint A | (y : A) * star (y : A) * (b : A) ∈ R},
      (P.ψ (P.τ * (b : A) * (q - ↑P.δ⁻¹ * (t : A))) : ℂ) ∂P.ν =
      if (↑(y * star y)⁻¹ : A) * ((P.quadricIndex q - t : skewAdjoint A) : A) ∈ R then
        ((P.ν.real {b : skewAdjoint A | (y : A) * star (y : A) * (b : A) ∈ R} : ℝ) : ℂ)
      else 0 := by
  -- 1. Build the frequency subgroup `H` and verify self-adjointness of `u⁻¹` and `w`.
  set u : Aˣ := y * star y
  have hu : IsSelfAdjoint (u : A) := IsSelfAdjoint.mul_star_self (y : A)
  have huinv : IsSelfAdjoint (↑u⁻¹ : A) := by
    rw [IsSelfAdjoint]
    have hmul : (u : A) * star (↑u⁻¹ : A) = 1 := by
      have := congrArg star (Units.inv_mul u)
      rwa [star_mul', star_one, hu.star_eq, mul_comm] at this
    calc star (↑u⁻¹ : A) = (↑u⁻¹ : A) * ((u : A) * star (↑u⁻¹ : A)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ := by rw [hmul, mul_one]
  let H : AddSubgroup (skewAdjoint A) :=
    { carrier := {b : skewAdjoint A | (y : A) * star (y : A) * (b : A) ∈ R}
      zero_mem' := by simp [R.zero_mem]
      add_mem' := fun {a b} ha hb ↦ by
        simpa [AddSubgroup.coe_add, mul_add] using R.add_mem ha hb
      neg_mem' := fun {a} ha ↦ by
        simpa [AddSubgroup.coe_neg, mul_neg] using R.neg_mem ha }
  have hH_carrier : (H : Set (skewAdjoint A)) =
      {b : skewAdjoint A | (y : A) * star (y : A) * (b : A) ∈ R} := (rfl)
  have hH_meas : MeasurableSet (H : Set (skewAdjoint A)) := by
    rw [hH_carrier]
    exact (hR.isClosed.preimage (continuous_const.mul continuous_subtypeVal)).measurableSet
  set w : A := q - ↑P.δ⁻¹ * (t : A)
  have hw_sa : star w = w := by
    rw [star_sub, hq_sa.star_eq, star_mul', P.star_δ_inv, skewAdjoint.star_val_eq, neg_mul_neg]
  have hw_eq : w = ↑P.δ⁻¹ * ((P.quadricIndex q - t : skewAdjoint A) : A) := by
    rw [AddSubgroup.coe_sub, mul_sub, P.coe_quadricIndex_of_isSelfAdjoint hq_sa, ← mul_assoc,
      Units.inv_mul, one_mul]
  -- 2. Define the character `χ` on `skewAdjoint A` and characterize triviality on `H`.
  let χ : AddChar (skewAdjoint A) Circle :=
    { toFun := fun b ↦ P.ψ (P.τ * (b : A) * w)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun b₁ b₂ ↦ by
        simp only [AddSubgroup.coe_add, mul_add, add_mul, AddChar.map_add_eq_mul] }
  have hmem_iff :
      (↑(y * star y)⁻¹ : A) * ((P.quadricIndex q - t : skewAdjoint A) : A) ∈ R ↔
        ∀ b ∈ H, χ b = 1 := by
    simp only [χ, AddChar.coe_mk]
    constructor
    · intro hx b hb
      have hbR : (u : A) * (b : A) ∈ R := by
        have hb' : b ∈ (H : Set (skewAdjoint A)) := hb
        rw [hH_carrier] at hb'
        simpa [u] using hb'
      have hprod : P.τ * (b : A) * w =
          P.τ * ↑P.δ⁻¹ * ((u : A) * (b : A)) *
            ((↑u⁻¹ : A) * ((P.quadricIndex q - t : skewAdjoint A) : A)) := by
        rw [hw_eq]
        have hu1 : (u : A) * (↑u⁻¹ : A) = 1 := Units.mul_inv u
        calc P.τ * (b : A) * (↑P.δ⁻¹ * ((P.quadricIndex q - t : skewAdjoint A) : A))
            = P.τ * ↑P.δ⁻¹ * (b : A) * ((u : A) * (↑u⁻¹ : A)) *
                ((P.quadricIndex q - t : skewAdjoint A) : A) := by
              rw [hu1]; ring
          _ = _ := by ring
      rw [hprod]
      exact hψR _ (R.mul_mem (R.mul_mem (R.mul_mem hτR hδinvR) hbR) hx)
    · intro hχ
      have hv_sa : star ((↑u⁻¹ : A) * w) = (↑u⁻¹ : A) * w := by
        rw [star_mul', hw_sa, huinv.star_eq, mul_comm]
      have hvR : (↑u⁻¹ : A) * w ∈ R := by
        refine hdual _ fun r hr ↦ ?_
        rw [P.ψ_mul_eq_ψ_τ_mul_sub_star hψstar hv_sa r]
        let c : skewAdjoint A :=
          ⟨r - star r, by rw [skewAdjoint.mem_iff, star_sub, star_star]; ring⟩
        have hcR : (c : A) ∈ R := R.sub_mem hr (hRstar r hr)
        let b : skewAdjoint A := huinv.mulSkewAdjoint c
        have hbH : b ∈ H := by
          have : b ∈ (H : Set (skewAdjoint A)) := by
            rw [hH_carrier]
            have heq : (y : A) * star (y : A) * (b : A) = (c : A) := by
              calc (y : A) * star (y : A) * (b : A)
                  = ((u : A) * (↑u⁻¹ : A)) * (c : A) := by
                    simp [b, IsSelfAdjoint.coe_mulSkewAdjoint, u, mul_assoc]
                _ = (c : A) := by rw [Units.mul_inv, one_mul]
            simpa [heq] using hcR
          exact this
        have harg : P.τ * (r - star r) * ((↑u⁻¹ : A) * w) = P.τ * (b : A) * w := by
          simp only [b, IsSelfAdjoint.coe_mulSkewAdjoint, c]
          ring
        rw [harg]
        exact hχ b hbH
      have hδv : (P.δ : A) * ((↑u⁻¹ : A) * w) ∈ R := R.mul_mem hδR hvR
      convert hδv using 1
      rw [hw_eq]
      have hδ1 : (P.δ : A) * (↑P.δ⁻¹ : A) = 1 := Units.mul_inv P.δ
      calc (↑u⁻¹ : A) * ((P.quadricIndex q - t : skewAdjoint A) : A)
          = ((P.δ : A) * (↑P.δ⁻¹ : A)) *
              ((↑u⁻¹ : A) * ((P.quadricIndex q - t : skewAdjoint A) : A)) := by
            rw [hδ1, one_mul]
        _ = (P.δ : A) * ((↑u⁻¹ : A) *
              (↑P.δ⁻¹ * ((P.quadricIndex q - t : skewAdjoint A) : A))) := by
            ring
  -- 3. Evaluate the integral over `H` by character orthogonality.
  rw [← hH_carrier]
  by_cases hx : (↑(y * star y)⁻¹ : A) * ((P.quadricIndex q - t : skewAdjoint A) : A) ∈ R
  · simp only [hx, ↓reduceIte]
    have hconst : ∀ b ∈ (H : Set (skewAdjoint A)),
        (P.ψ (P.τ * (b : A) * w) : ℂ) = 1 := fun b hb ↦ by
      have := hmem_iff.mp hx b hb
      simp [χ] at this
      simp [this]
    rw [setIntegral_congr_fun hH_meas hconst, setIntegral_const, Complex.real_smul, mul_one]
  · simp only [hx, ↓reduceIte]
    have hne : ¬∀ b ∈ H, χ b = 1 := mt hmem_iff.mpr hx
    push Not at hne
    obtain ⟨v, hvH, hχv⟩ := hne
    have h0 := χ.setIntegral_vadd_addSubgroup_eq_zero P.ν H 0 hvH hχv
    simpa [χ, zero_vadd] using h0

/-- **Slab identity by character orthogonality.** Integrating `f(x) · P.ψ(P.τ b (x* J x - δ⁻¹ t))`
first over the compact open frequency subgroup `{b | y * star y * b ∈ R}` produces the volume of
that subgroup times the integral of `f` over the slab
`{x | (y * star y)⁻¹ * (P.quadricIndex (x* J x) - t) ∈ R}`. -/
theorem setIntegral_mul_ψ_eq_slab {ι : Type*} [Fintype ι] (R : Subring A)
    (hR : IsCompact (R : Set A)) (hRstar : ∀ r ∈ R, star r ∈ R)
    (hτR : P.τ ∈ R) (hδR : (P.δ : A) ∈ R) (hδinvR : (↑P.δ⁻¹ : A) ∈ R)
    (hψstar : ∀ z, P.ψ (z + star z) = 1) (hψR : ∀ r ∈ R, P.ψ r = 1)
    (hdual : ∀ a, (∀ r ∈ R, P.ψ (a * r) = 1) → a ∈ R)
    {J : Matrix ι ι A} (hJ : J.IsHermitian)
    {f : (ι → A) → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (t : skewAdjoint A) (y : Aˣ) :
    ∫ b in {b : skewAdjoint A | (y : A) * star (y : A) * (b : A) ∈ R},
      (∫ x : ι → A, f x * P.ψ (P.τ * (b : A) * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * (t : A)))) ∂P.ν =
      ((P.ν.real {b : skewAdjoint A | (y : A) * star (y : A) * (b : A) ∈ R} : ℝ) : ℂ) *
        ∫ x in {x : ι → A |
          (↑(y * star y)⁻¹ : A) * ((P.quadricIndex (star x ⬝ᵥ J *ᵥ x) - t : skewAdjoint A) : A) ∈
            R}, f x := by
  classical
  have := P.isAddHaarMeasure_volume
  set u : Aˣ := y * star y
  have hu : IsSelfAdjoint (u : A) := IsSelfAdjoint.mul_star_self (y : A)
  have huinv : IsSelfAdjoint (↑u⁻¹ : A) := by
    rw [IsSelfAdjoint]
    have hmul : (u : A) * star (↑u⁻¹ : A) = 1 := by
      have := congrArg star (Units.inv_mul u)
      rwa [star_mul', star_one, hu.star_eq, mul_comm] at this
    calc star (↑u⁻¹ : A) = (↑u⁻¹ : A) * ((u : A) * star (↑u⁻¹ : A)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ := by rw [hmul, mul_one]
  set H : Set (skewAdjoint A) := {b : skewAdjoint A | (y : A) * star (y : A) * (b : A) ∈ R}
  have hR_skew_compact : IsCompact {b : skewAdjoint A | (b : A) ∈ R} := by
    have hclosed : IsClosed (skewAdjoint A : Set A) := isClosed_skewAdjoint
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr <| by
      convert hR.inter_right hclosed using 1
      ext x; simp [Set.mem_image, Set.mem_inter_iff]
  have hH_compact : IsCompact H := by
    have hmul_inv : Continuous huinv.mulSkewAdjoint :=
      continuous_induced_rng.mpr (by
        have hc : Continuous fun b : skewAdjoint A ↦ (↑u⁻¹ : A) * (b : A) := by fun_prop
        simpa only [Function.comp_def, IsSelfAdjoint.coe_mulSkewAdjoint] using hc)
    have himg : H = huinv.mulSkewAdjoint '' {b : skewAdjoint A | (b : A) ∈ R} := by
      ext b
      simp only [H, Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨fun hb ↦ ⟨hu.mulSkewAdjoint b,
        by simpa [IsSelfAdjoint.coe_mulSkewAdjoint, u] using hb, ?_⟩, ?_⟩
      · ext; simp [IsSelfAdjoint.coe_mulSkewAdjoint, ← mul_assoc]
      · rintro ⟨c, hc, rfl⟩
        have hc' : (c : A) ∈ R := hc
        have heq : (y : A) * star (y : A) * (huinv.mulSkewAdjoint c : A) = (c : A) := by
          calc (y : A) * star (y : A) * (huinv.mulSkewAdjoint c : A)
              = ((u : A) * (↑u⁻¹ : A)) * (c : A) := by
                simp [IsSelfAdjoint.coe_mulSkewAdjoint, u, mul_assoc]
            _ = (c : A) := by rw [Units.mul_inv, one_mul]
        rwa [heq]
    rw [himg]
    exact hR_skew_compact.image hmul_inv
  -- Fubini: swap the outer integral over compact `H` and inner integral over `tsupport f`.
  let K : Set (ι → A) := tsupport f
  have hK_compact : IsCompact K := hfc
  let g : skewAdjoint A × (ι → A) → ℂ :=
    fun p ↦ f p.2 * P.ψ (P.τ * (p.1 : A) * (star p.2 ⬝ᵥ J *ᵥ p.2 - ↑P.δ⁻¹ * (t : A)))
  have hg_cont : Continuous g := by
    refine (hf.comp continuous_snd).mul (continuous_subtypeVal.comp (P.continuous_ψ.comp ?_))
    have hquad : Continuous fun x : ι → A ↦ star x ⬝ᵥ J *ᵥ x :=
      Continuous.dotProduct (continuous_star.comp continuous_id)
        (continuous_const.matrix_mulVec continuous_id)
    exact (continuous_const.mul (continuous_subtypeVal.comp continuous_fst)).mul
      ((hquad.comp continuous_snd).sub continuous_const)
  have hint_prod :
      Integrable g ((P.ν.restrict H).prod ((volume : Measure (ι → A)).restrict K)) := by
    rw [Measure.prod_restrict]
    exact hg_cont.continuousOn.integrableOn_compact (hH_compact.prod hK_compact)
  have hinner_K (b : skewAdjoint A) :
      ∫ x : ι → A, g (b, x) = ∫ x in K, g (b, x) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [g, image_eq_zero_of_notMem_tsupport hx]).symm
  have hswap : ∫ b in H, (∫ x : ι → A, g (b, x)) ∂P.ν =
      ∫ x in K, f x * ∫ b in H,
        (P.ψ (P.τ * (b : A) * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * (t : A))) : ℂ) ∂P.ν := by
    simp_rw [hinner_K]
    rw [integral_integral_swap hint_prod]
    refine setIntegral_congr_fun hK_compact.isClosed.measurableSet fun x _ ↦ ?_
    exact integral_const_mul (f x) _
  set slab : Set (ι → A) :=
    {x : ι → A |
      (↑(y * star y)⁻¹ : A) * ((P.quadricIndex (star x ⬝ᵥ J *ᵥ x) - t : skewAdjoint A) : A) ∈ R}
  have hchar_int (x : ι → A) :
      ∫ b in H, (P.ψ (P.τ * (b : A) * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * (t : A))) : ℂ) ∂P.ν =
        if x ∈ slab then ((P.ν.real H : ℝ) : ℂ) else 0 := by
    have hq_sa : IsSelfAdjoint (star x ⬝ᵥ J *ᵥ x) := by
      calc star (star x ⬝ᵥ J *ᵥ x)
          = star (J *ᵥ x) ⬝ᵥ x := by rw [star_dotProduct, star_star]
        _ = (star x ᵥ* Jᴴ) ⬝ᵥ x := by rw [Matrix.star_mulVec]
        _ = star x ⬝ᵥ J *ᵥ x := by rw [hJ.eq, Matrix.dotProduct_mulVec]
    exact P.setIntegral_ψ_mul_selfAdjoint_eq_ite R hR hRstar hτR hδR hδinvR hψstar hψR hdual
      hq_sa t y
  rw [hswap]
  have hslab_meas : MeasurableSet slab := by
    have hcont : Continuous fun x : ι → A ↦
        (↑(y * star y)⁻¹ : A) *
          ((P.quadricIndex (star x ⬝ᵥ J *ᵥ x) - t : skewAdjoint A) : A) := by
      have hquad : Continuous fun x : ι → A ↦ star x ⬝ᵥ J *ᵥ x :=
        Continuous.dotProduct (continuous_star.comp continuous_id)
          (continuous_const.matrix_mulVec continuous_id)
      exact continuous_const.mul (continuous_subtypeVal.comp
        ((P.continuous_quadricIndex.comp hquad).sub continuous_const))
    exact hR.isClosed.preimage hcont |>.measurableSet
  calc ∫ x in K, f x * ∫ b in H,
          (P.ψ (P.τ * (b : A) * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * (t : A))) : ℂ) ∂P.ν
      = ∫ x in K, slab.indicator (fun x ↦ f x * ((P.ν.real H : ℝ) : ℂ)) x :=
        setIntegral_congr_fun hK_compact.isClosed.measurableSet fun x _ ↦ by
          rw [hchar_int x]; by_cases hx : x ∈ slab <;> simp [hx]
    _ = ∫ x in K ∩ slab, f x * ((P.ν.real H : ℝ) : ℂ) := by
        rw [setIntegral_indicator hslab_meas]
    _ = ((P.ν.real H : ℝ) : ℂ) * ∫ x in K ∩ slab, f x := by
        simp_rw [mul_comm (f _), integral_const_mul]
    _ = ((P.ν.real H : ℝ) : ℂ) * ∫ x in slab, f x := by
        congr 1
        calc ∫ x in K ∩ slab, f x
            = ∫ x in slab, K.indicator f x := by
              rw [setIntegral_indicator hK_compact.isClosed.measurableSet, Set.inter_comm]
          _ = ∫ x in slab, f x := setIntegral_congr_fun hslab_meas fun x _ ↦ by
              by_cases hx : x ∈ K
              · simp [hx]
              · simp [hx, image_eq_zero_of_notMem_tsupport hx]

end IntegralSubring

section DisintegrationDensity

variable {P : HermitianPlace A} [ContinuousStar A] [T2Space A] [SecondCountableTopology A]
  [BorelSpace A]

omit [T2Space A] in
/-- Along a disintegration `hl` of `μ` along a matrix `J`, the integral of a measurable function
`f : (ι → A) → ℝ≥0∞` over the slab `{x | P.quadricIndex (x* J x) ∈ S}` equals the integral of
`β ↦ ∫⁻ x, f x ∂l β` over `S`. -/
theorem IsDisintegration.setLIntegral_quadricIndex_mem {ι : Type*} [Fintype ι]
    {J : Matrix ι ι A} {μ : Measure (ι → A)} {l : skewAdjoint A → Measure (ι → A)}
    (hl : P.IsDisintegration J μ l) {f : (ι → A) → ℝ≥0∞} (hf : Measurable f)
    {S : Set (skewAdjoint A)} (hS : MeasurableSet S) :
    ∫⁻ x in {x : ι → A | P.quadricIndex (star x ⬝ᵥ J *ᵥ x) ∈ S}, f x ∂μ =
      ∫⁻ β in S, ∫⁻ x, f x ∂l β ∂P.ν := by
  have hquad : Measurable fun x : ι → A ↦ P.quadricIndex (star x ⬝ᵥ J *ᵥ x) :=
    P.measurable_quadricIndex.comp
      (Continuous.dotProduct (continuous_star.comp continuous_id)
        (continuous_const.matrix_mulVec continuous_id)).measurable
  have hpre : MeasurableSet {x : ι → A | P.quadricIndex (star x ⬝ᵥ J *ᵥ x) ∈ S} := hS.preimage hquad
  rw [← lintegral_indicator hpre]
  have hF : Measurable (fun p : skewAdjoint A × (ι → A) ↦ S.indicator (fun _ ↦ f p.2) p.1) := by
    have hprod : MeasurableSet (S ×ˢ (Set.univ : Set (ι → A))) := hS.prod MeasurableSet.univ
    convert (hf.comp measurable_snd).indicator hprod using 1
    ext ⟨β, x⟩
    by_cases hβ : β ∈ S <;> simp [hβ]
  have key := P.lintegral_quadricIndex hl.lintegral_eq hF
  have hlhs : (fun x ↦ S.indicator (fun _ ↦ f x) (P.quadricIndex (star x ⬝ᵥ J *ᵥ x))) =
      {x : ι → A | P.quadricIndex (star x ⬝ᵥ J *ᵥ x) ∈ S}.indicator f := by
    ext x; by_cases hx : P.quadricIndex (star x ⬝ᵥ J *ᵥ x) ∈ S <;> simp [hx]
  rw [hlhs] at key
  rw [key, ← lintegral_indicator hS]
  refine lintegral_congr fun β ↦ ?_
  by_cases hβ : β ∈ S <;> simp [hβ]

/-- **Local densities by Fourier inversion.** Let `R` be a compact subring of volume `1`, stable
under `star`, containing `P.τ`, `P.δ`, and `P.δ⁻¹`, and self-dual for `P.ψ` with
`∀ z, P.ψ (z + star z) = 1`. For any disintegration `l` of `volume` along a hermitian matrix `J`,
any compactly supported continuous `f : C_c(ι → A, ℝ≥0)`, and any skew `t`, if the frequency
function `b ↦ ∫ x, (f x : ℂ) * P.ψ (P.τ b (x* J x - δ⁻¹ t))` is `P.ν`-integrable, then its
integral equals `((∫⁻ x, (f x : ℝ≥0∞) ∂l t).toReal : ℂ)`. -/
theorem IsDisintegration.integral_skewMeasure_eq_toReal_lintegral {ι : Type*} [Fintype ι]
    (R : Subring A) (hR : IsCompact (R : Set A)) (hμ : volume (R : Set A) = 1)
    (hRstar : ∀ r ∈ R, star r ∈ R)
    (hτR : P.τ ∈ R) (hδR : (P.δ : A) ∈ R) (hδinvR : (↑P.δ⁻¹ : A) ∈ R)
    (hψstar : ∀ z, P.ψ (z + star z) = 1) (hψR : ∀ r ∈ R, P.ψ r = 1)
    (hdual : ∀ a, (∀ r ∈ R, P.ψ (a * r) = 1) → a ∈ R)
    {J : Matrix ι ι A} (hJ : J.IsHermitian) {l : skewAdjoint A → Measure (ι → A)}
    (hl : P.IsDisintegration J volume l) (f : C_c(ι → A, ℝ≥0)) (t : skewAdjoint A)
    (hint : Integrable (fun b : skewAdjoint A ↦
      ∫ x : ι → A, ((f x : ℝ) : ℂ) *
        P.ψ (P.τ * (b : A) * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * (t : A)))) P.ν) :
    ∫ b : skewAdjoint A,
      (∫ x : ι → A, ((f x : ℝ) : ℂ) *
        P.ψ (P.τ * (b : A) * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * (t : A)))) ∂P.ν =
      ((∫⁻ x, (f x : ℝ≥0∞) ∂l t).toReal : ℂ) := by
  have := P.isAddHaarMeasure_volume
  have hRo : IsOpen (R : Set A) := R.toAddSubgroup.isOpen_of_addHaar_pos_ne_top volume
    hR.isClosed.measurableSet (by simp [hμ]) (by simp [hμ])
  have hR_skew_one : P.ν {b : skewAdjoint A | (b : A) ∈ R} = 1 :=
    P.ν_skewAdjoint_inter_eq_one R hμ hRstar hτR hδR hδinvR
  have hR_skew_meas : MeasurableSet {b : skewAdjoint A | (b : A) ∈ R} :=
    hR.isClosed.preimage continuous_subtypeVal |>.measurableSet
  -- Choose a sequence of units `y n → 0`.
  obtain ⟨y, hy⟩ := P.exists_seq_units_tendsto_zero
  let F : skewAdjoint A → ℂ := fun b ↦
    ∫ x : ι → A, ((f x : ℝ) : ℂ) * P.ψ (P.τ * (b : A) * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * (t : A)))
  let B (n : ℕ) : Set (skewAdjoint A) :=
    {b : skewAdjoint A | (y n : A) * star (y n : A) * (b : A) ∈ R}
  let T (n : ℕ) : Set (skewAdjoint A) :=
    {β : skewAdjoint A | (↑(y n * star (y n))⁻¹ : A) * ((β - t : skewAdjoint A) : A) ∈ R}
  have hB_meas (n : ℕ) : MeasurableSet (B n) :=
    (hR.isClosed.preimage (continuous_const.mul continuous_subtypeVal)).measurableSet
  have hT_meas (n : ℕ) : MeasurableSet (T n) :=
    (hR.isClosed.preimage (continuous_const.mul
      (continuous_subtypeVal.comp (continuous_id.sub continuous_const)))).measurableSet
  -- Measure of `B n` and `T n`.
  have hνB (n : ℕ) : P.ν (B n) = (distribHaarChar A (y n) : ℝ≥0∞)⁻¹ := by
    simpa [B, hR_skew_one, IsSelfAdjoint.coe_mulSkewAdjoint] using
      P.ν_preimage_mul_star_self (y n) hR_skew_meas
  have hνT (n : ℕ) : P.ν (T n) = (distribHaarChar A (y n) : ℝ≥0∞) := by
    have hpre : T n = (· + (-t)) ⁻¹'
        {β : skewAdjoint A | (↑(y n * star (y n))⁻¹ : A) * (β : A) ∈ R} := by
      ext β
      simp only [T, Set.mem_ofPred_eq, Set.mem_preimage, sub_eq_add_neg]
    rw [hpre, measure_preimage_add_right]
    have hinv : (↑(y n * star (y n))⁻¹ : A) = (↑(y n)⁻¹ : A) * star (↑(y n)⁻¹ : A) := by
      have hstar_inv : (↑(star (y n))⁻¹ : A) = star (↑(y n)⁻¹ : A) := by
        have hmul : (star (y n : A)) * star (↑(y n)⁻¹ : A) = 1 := by
          rw [← star_mul', Units.mul_inv, star_one]
        calc (↑(star (y n))⁻¹ : A)
            = (↑(star (y n))⁻¹ : A) * ((star (y n : A)) * star (↑(y n)⁻¹ : A)) := by
              rw [hmul, mul_one]
          _ = star (↑(y n)⁻¹ : A) := by
              rw [← mul_assoc]
              have h1 : (↑(star (y n))⁻¹ : A) * star (y n : A) = 1 := Units.inv_mul (star (y n))
              rw [h1, one_mul]
      rw [mul_inv, Units.val_mul, hstar_inv, mul_comm]
    have hmeas_inv :
        P.ν {β : skewAdjoint A | (↑(y n)⁻¹ : A) * star (↑(y n)⁻¹ : A) * (β : A) ∈ R} =
        (distribHaarChar A (y n)⁻¹ : ℝ≥0∞)⁻¹ * 1 := by
      simpa [hR_skew_one, IsSelfAdjoint.coe_mulSkewAdjoint] using
        P.ν_preimage_mul_star_self (y n)⁻¹ hR_skew_meas
    simp_rw [hinv]
    rw [hmeas_inv, mul_one, map_inv, ENNReal.coe_inv distribHaarChar_pos.ne', inv_inv]
  have hνB_mul_T (n : ℕ) : P.ν (B n) * P.ν (T n) = 1 := by
    rw [hνB, hνT, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 distribHaarChar_pos.ne')
      ENNReal.coe_ne_top]
  -- LHS limit: `∫ b in B n, F b ∂P.ν → ∫ b, F b ∂P.ν` by dominated convergence.
  have hlhs_lim : Tendsto (fun n ↦ ∫ b in B n, F b ∂P.ν) atTop (𝓝 (∫ b, F b ∂P.ν)) := by
    have hrewrite (n : ℕ) : ∫ b in B n, F b ∂P.ν = ∫ b, (B n).indicator F b ∂P.ν :=
      (integral_indicator (hB_meas n)).symm
    simp_rw [hrewrite]
    refine tendsto_integral_of_dominated_convergence (fun b ↦ ‖F b‖)
      (fun n ↦ hint.aestronglyMeasurable.indicator (hB_meas n)) hint.norm
      (fun n ↦ Filter.Eventually.of_forall fun b ↦ ?_)
      (Filter.Eventually.of_forall fun b ↦ ?_)
    · by_cases hb : b ∈ B n <;> simp [hb]
    · have h0 : Tendsto (fun n ↦ (y n : A) * star (y n : A) * (b : A)) atTop (𝓝 0) := by
        simpa using ((hy.mul ((continuous_star.tendsto 0).comp hy)).mul_const (b : A))
      have hev : ∀ᶠ n in atTop, b ∈ B n := h0.eventually (hRo.mem_nhds R.zero_mem)
      exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ (Set.indicator_of_mem hn F).symm)
  -- RHS: rewrite each `∫ b in B n, F b ∂P.ν` using the slab identity and disintegration.
  let g : skewAdjoint A → ℝ≥0∞ := fun β ↦ ∫⁻ x, (f x : ℝ≥0∞) ∂l β
  have hg_cont : Continuous g := hl.continuous_lintegral f
  have hg_lt : g t < ∞ := hl.lintegral_lt_top f t
  have hrhs_eq (n : ℕ) :
      ∫ b in B n, F b ∂P.ν = ((P.ν (B n) * ∫⁻ β in T n, g β ∂P.ν).toReal : ℂ) := by
    have hslab := P.setIntegral_mul_ψ_eq_slab R hR hRstar hτR hδR hδinvR hψstar hψR hdual hJ
      (f := fun x ↦ ((f x : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp f.continuous))
      (f.hasCompactSupport.comp_left (g := fun r : ℝ≥0 ↦ ((r : ℝ) : ℂ)) Complex.ofReal_zero)
      t (y n)
    rw [hslab]
    have hslab_set : {x : ι → A |
        (↑(y n * star (y n))⁻¹ : A) *
          ((P.quadricIndex (star x ⬝ᵥ J *ᵥ x) - t : skewAdjoint A) : A) ∈ R} =
        {x : ι → A | P.quadricIndex (star x ⬝ᵥ J *ᵥ x) ∈ T n} := (rfl)
    rw [hslab_set]
    have hreal : ∫ x in {x : ι → A | P.quadricIndex (star x ⬝ᵥ J *ᵥ x) ∈ T n},
        ((f x : ℝ) : ℂ) =
        ((∫⁻ x in {x : ι → A | P.quadricIndex (star x ⬝ᵥ J *ᵥ x) ∈ T n},
          (f x : ℝ≥0∞)).toReal : ℂ) := by
      have h1 : ∫ x in {x : ι → A | P.quadricIndex (star x ⬝ᵥ J *ᵥ x) ∈ T n},
          ((f x : ℝ) : ℂ) = Complex.ofReal
            (∫ x in {x : ι → A | P.quadricIndex (star x ⬝ᵥ J *ᵥ x) ∈ T n}, (f x : ℝ)) :=
        integral_ofReal
      rw [h1]
      congr 1
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ (f x).coe_nonneg)
        (NNReal.continuous_coe.comp f.continuous).aestronglyMeasurable]
      congr 1
      exact lintegral_congr fun x ↦ ENNReal.ofReal_coe_nnreal
    rw [hreal, hl.setLIntegral_quadricIndex_mem (f := fun x ↦ (f x : ℝ≥0∞))
      (ENNReal.continuous_coe.comp f.continuous).measurable (hT_meas n),
      ← Complex.ofReal_mul, Measure.real_def, ENNReal.toReal_mul]
  -- Neighbourhood shrinking: `T n` eventually lies inside any neighbourhood `U` of `t`.
  have hT_shrink : ∀ U ∈ 𝓝 t, ∀ᶠ n in atTop, T n ⊆ U := by
    intro U hU
    rw [nhds_induced] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨V', hV'V, hV'o, htV'⟩ := mem_nhds_iff.mp hV
    have hcont : Continuous (fun p : A × A ↦ (t : A) + p.1 * p.2) :=
      continuous_const.add (continuous_fst.mul continuous_snd)
    have hpre_open : IsOpen ((fun p : A × A ↦ (t : A) + p.1 * p.2) ⁻¹' V') :=
      hV'o.preimage hcont
    have hsub : ({(0 : A)} : Set A) ×ˢ (R : Set A) ⊆
        (fun p : A × A ↦ (t : A) + p.1 * p.2) ⁻¹' V' := by
      rintro ⟨a, r⟩ ⟨rfl, _⟩
      simpa using htV'
    obtain ⟨W, _, hWo, _, h0W, hR_sub, hWR⟩ :=
      generalized_tube_lemma isCompact_singleton hR hpre_open hsub
    have hyy : Tendsto (fun n ↦ (y n : A) * star (y n : A)) atTop (𝓝 0) := by
      simpa using hy.mul ((continuous_star.tendsto 0).comp hy)
    filter_upwards [hyy.eventually (hWo.mem_nhds (h0W rfl))] with n hn β hβ
    refine hVU (hV'V ?_)
    have hβ_eq : (β : A) = (t : A) + ((y n : A) * star (y n : A)) *
        ((↑(y n * star (y n))⁻¹ : A) * ((β - t : skewAdjoint A) : A)) := by
      have hmul : (y n : A) * star (y n : A) = ((y n * star (y n) : Aˣ) : A) := by simp
      rw [← mul_assoc, hmul, Units.mul_inv, one_mul, AddSubgroup.coe_sub, add_sub_cancel]
    have hβ' : (↑(y n * star (y n))⁻¹ : A) * ((β - t : skewAdjoint A) : A) ∈ (R : Set A) := hβ
    rw [hβ_eq]
    exact hWR (Set.mk_mem_prod hn (hR_sub hβ'))
  -- Conclude `P.ν (B n) * ∫⁻ β in T n, g β ∂P.ν → g t`, hence RHS → `((g t).toReal : ℂ)`.
  have havg_lim : Tendsto (fun n ↦ P.ν (B n) * ∫⁻ β in T n, g β ∂P.ν) atTop (𝓝 (g t)) := by
    rw [ENNReal.tendsto_nhds hg_lt.ne]
    intro ε hε
    have hU : {β : skewAdjoint A | g β ∈ Set.Icc (g t - ε) (g t + ε)} ∈ 𝓝 t := by
      have hnbhd : Set.Icc (g t - ε) (g t + ε) ∈ 𝓝 (g t) := by
        by_cases hg0 : g t = 0
        · rw [hg0, zero_tsub, zero_add]
          exact Filter.mem_of_superset (Iic_mem_nhds hε) fun x hx ↦ ⟨zero_le, hx⟩
        · exact Icc_mem_nhds (ENNReal.sub_lt_self hg_lt.ne hg0 hε.ne')
            (ENNReal.lt_add_right hg_lt.ne hε.ne')
      exact hg_cont.continuousAt hnbhd
    filter_upwards [hT_shrink _ hU] with n hn
    refine ⟨?_, ?_⟩
    · calc g t - ε = P.ν (B n) * (P.ν (T n) * (g t - ε)) := by
            rw [← mul_assoc, hνB_mul_T, one_mul]
        _ = P.ν (B n) * ∫⁻ _ in T n, (g t - ε) ∂P.ν := by rw [setLIntegral_const]; ring
        _ ≤ P.ν (B n) * ∫⁻ β in T n, g β ∂P.ν :=
            mul_le_mul_right (setLIntegral_mono' (hT_meas n) fun β hβ ↦ (hn hβ).1) _
    · calc P.ν (B n) * ∫⁻ β in T n, g β ∂P.ν
          ≤ P.ν (B n) * ∫⁻ _ in T n, (g t + ε) ∂P.ν :=
            mul_le_mul_right (setLIntegral_mono' (hT_meas n) fun β hβ ↦ (hn hβ).2) _
        _ = P.ν (B n) * (P.ν (T n) * (g t + ε)) := by rw [setLIntegral_const]; ring
        _ = g t + ε := by rw [← mul_assoc, hνB_mul_T, one_mul]
  have hrhs_lim : Tendsto (fun n ↦ ∫ b in B n, F b ∂P.ν) atTop (𝓝 ((g t).toReal : ℂ)) := by
    simp_rw [hrhs_eq]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((ENNReal.continuousAt_toReal hg_lt.ne).tendsto.comp havg_lim)
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

/-- **Unconditional upper bound on local densities.** Without assuming integrability of the
frequency function, the extended norm of its Bochner integral (which is `0` when not integrable)
is at most `∫⁻ x, (f x : ℝ≥0∞) ∂l t`. -/
theorem IsDisintegration.enorm_localDensity_le {ι : Type*} [Fintype ι]
    (R : Subring A) (hR : IsCompact (R : Set A)) (hμ : volume (R : Set A) = 1)
    (hRstar : ∀ r ∈ R, star r ∈ R)
    (hτR : P.τ ∈ R) (hδR : (P.δ : A) ∈ R) (hδinvR : (↑P.δ⁻¹ : A) ∈ R)
    (hψstar : ∀ z, P.ψ (z + star z) = 1) (hψR : ∀ r ∈ R, P.ψ r = 1)
    (hdual : ∀ a, (∀ r ∈ R, P.ψ (a * r) = 1) → a ∈ R)
    {J : Matrix ι ι A} (hJ : J.IsHermitian) {l : skewAdjoint A → Measure (ι → A)}
    (hl : P.IsDisintegration J volume l) (f : C_c(ι → A, ℝ≥0)) (t : skewAdjoint A) :
    ‖∫ b : skewAdjoint A,
      (∫ x : ι → A, ((f x : ℝ) : ℂ) *
        P.ψ (P.τ * (b : A) * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * (t : A)))) ∂P.ν‖ₑ ≤
      ∫⁻ x, (f x : ℝ≥0∞) ∂l t := by
  by_cases hint : Integrable (fun b : skewAdjoint A ↦
      ∫ x : ι → A, ((f x : ℝ) : ℂ) *
        P.ψ (P.τ * (b : A) * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * (t : A)))) P.ν
  · rw [hl.integral_skewMeasure_eq_toReal_lintegral R hR hμ hRstar hτR hδR hδinvR hψstar hψR
      hdual hJ f t hint, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hl.lintegral_lt_top f t).ne]
  · rw [integral_undef hint, eNorm_zero]
    exact zero_le

/-- **Fourier inversion for the measure of a residue class.** If the class Gauss sum
`b ↦ R.classGaussSum volume P.ψ P.τ J g x₀ (↑P.δ⁻¹ * t) b` is `P.ν`-integrable, its integral
equals `((l t (R.residueClass g x₀)).toReal : ℂ)`. -/
theorem IsDisintegration.integral_classGaussSum {ι : Type*} [Fintype ι]
    (R : Subring A) (hR : IsCompact (R : Set A)) (hμ : volume (R : Set A) = 1)
    (hRstar : ∀ r ∈ R, star r ∈ R)
    (hτR : P.τ ∈ R) (hδR : (P.δ : A) ∈ R) (hδinvR : (↑P.δ⁻¹ : A) ∈ R)
    (hψstar : ∀ z, P.ψ (z + star z) = 1) (hψR : ∀ r ∈ R, P.ψ r = 1)
    (hdual : ∀ a, (∀ r ∈ R, P.ψ (a * r) = 1) → a ∈ R)
    {J : Matrix ι ι A} (hJ : J.IsHermitian) {l : skewAdjoint A → Measure (ι → A)}
    (hl : P.IsDisintegration J volume l) (g : Aˣ) (x₀ : ι → A) (t : skewAdjoint A)
    (hint : Integrable (fun b : skewAdjoint A ↦
      R.classGaussSum volume P.ψ P.τ J g x₀ (↑P.δ⁻¹ * (t : A)) (b : A)) P.ν) :
    ∫ b : skewAdjoint A, R.classGaussSum volume P.ψ P.τ J g x₀ (↑P.δ⁻¹ * (t : A)) (b : A) ∂P.ν =
      ((l t (R.residueClass g x₀)).toReal : ℂ) := by
  have := P.isAddHaarMeasure_volume
  have hRo : IsOpen (R : Set A) := R.toAddSubgroup.isOpen_of_addHaar_pos_ne_top volume
    hR.isClosed.measurableSet (by simp [hμ]) (by simp [hμ])
  let f : C_c(ι → A, ℝ≥0) :=
    { toFun := (R.residueClass g x₀).indicator 1
      continuous_toFun := continuous_indicator (by
        rw [frontier_eq_closure_inter_closure,
          (R.isCompact_residueClass hR g x₀).isClosed.closure_eq,
          (R.isOpen_residueClass hRo g x₀).isClosed_compl.closure_eq, Set.inter_compl_self]
        exact fun _ h ↦ h.elim) continuousOn_const
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
        (R.isCompact_residueClass hR g x₀) Set.support_indicator_subset }
  have hmeas : MeasurableSet (R.residueClass g x₀) :=
    (R.isCompact_residueClass hR g x₀).isClosed.measurableSet
  have hgauss (b : skewAdjoint A) :
      ∫ x : ι → A, ((f x : ℝ) : ℂ) *
          P.ψ (P.τ * (b : A) * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * (t : A))) =
        R.classGaussSum volume P.ψ P.τ J g x₀ (↑P.δ⁻¹ * (t : A)) (b : A) := by
    rw [Subring.classGaussSum_def, ← integral_indicator hmeas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ R.residueClass g x₀ <;> simp [f, hx]
  have hlint : ∫⁻ x, (f x : ℝ≥0∞) ∂l t = l t (R.residueClass g x₀) := by
    have hfun : (fun x ↦ (f x : ℝ≥0∞)) = (R.residueClass g x₀).indicator 1 := by
      ext x; by_cases hx : x ∈ R.residueClass g x₀ <;> simp [f, hx]
    rw [hfun, lintegral_indicator_one hmeas]
  have hint' : Integrable (fun b : skewAdjoint A ↦
      ∫ x : ι → A, ((f x : ℝ) : ℂ) *
        P.ψ (P.τ * (b : A) * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * (t : A)))) P.ν := by
    simpa only [hgauss] using hint
  have key := hl.integral_skewMeasure_eq_toReal_lintegral R hR hμ hRstar hτR hδR hδinvR
    hψstar hψR hdual hJ f t hint'
  simpa only [hgauss, hlint] using key

/-- **Upper bound for the measure of a residue class by the `L¹` norm of class Gauss sums.** -/
theorem IsDisintegration.measure_residueClass_le_lintegral {ι : Type*} [Fintype ι]
    (R : Subring A) (hR : IsCompact (R : Set A)) (hμ : volume (R : Set A) = 1)
    (hRstar : ∀ r ∈ R, star r ∈ R)
    (hτR : P.τ ∈ R) (hδR : (P.δ : A) ∈ R) (hδinvR : (↑P.δ⁻¹ : A) ∈ R)
    (hψstar : ∀ z, P.ψ (z + star z) = 1) (hψR : ∀ r ∈ R, P.ψ r = 1)
    (hdual : ∀ a, (∀ r ∈ R, P.ψ (a * r) = 1) → a ∈ R)
    {J : Matrix ι ι A} (hJ : J.IsHermitian) {l : skewAdjoint A → Measure (ι → A)}
    (hl : P.IsDisintegration J volume l) (g : Aˣ) (x₀ : ι → A) (t : skewAdjoint A) :
    l t (R.residueClass g x₀) ≤
      ∫⁻ b : skewAdjoint A,
        ‖R.classGaussSum volume P.ψ P.τ J g x₀ (↑P.δ⁻¹ * (t : A)) (b : A)‖ₑ ∂P.ν := by
  have := P.isAddHaarMeasure_volume
  have := polishSpace_of_weaklyLocallyCompactSpace A
  by_cases htop :
      ∫⁻ b : skewAdjoint A,
        ‖R.classGaussSum volume P.ψ P.τ J g x₀ (↑P.δ⁻¹ * (t : A)) (b : A)‖ₑ ∂P.ν = ⊤
  · rw [htop]; exact le_top
  have hcont : Continuous fun b : skewAdjoint A ↦
      R.classGaussSum volume P.ψ P.τ J g x₀ (↑P.δ⁻¹ * (t : A)) (b : A) :=
    (R.continuous_classGaussSum volume P.ψ P.τ J g x₀ hR P.continuous_ψ).comp
      (continuous_const.prodMk continuous_subtypeVal)
  have hint : Integrable (fun b : skewAdjoint A ↦
      R.classGaussSum volume P.ψ P.τ J g x₀ (↑P.δ⁻¹ * (t : A)) (b : A)) P.ν :=
    ⟨hcont.aestronglyMeasurable, lt_top_iff_ne_top.mpr htop⟩
  have hfin : l t (R.residueClass g x₀) ≠ ⊤ :=
    have := IsDisintegration.regular P hl t
    (R.isCompact_residueClass hR g x₀).measure_lt_top.ne
  have heq := hl.integral_classGaussSum R hR hμ hRstar hτR hδR hδinvR hψstar hψR hdual hJ
    g x₀ t hint
  calc l t (R.residueClass g x₀)
      = ‖((l t (R.residueClass g x₀)).toReal : ℂ)‖ₑ := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hfin]
    _ = ‖∫ b : skewAdjoint A,
          R.classGaussSum volume P.ψ P.τ J g x₀ (↑P.δ⁻¹ * (t : A)) (b : A) ∂P.ν‖ₑ := by
        rw [heq]
    _ ≤ ∫⁻ b : skewAdjoint A,
          ‖R.classGaussSum volume P.ψ P.τ J g x₀ (↑P.δ⁻¹ * (t : A)) (b : A)‖ₑ ∂P.ν :=
        eNorm_integral_le_lintegral_eNorm _

/-- **Ideal zeta bound on the fibre measure of a residue class.** Under the valuation-pair
hypothesis `R.IsValuationPair`, for unimodular hermitian `J` (with inverse `K` over `R`) and
`2 * m + 1 ≤ #ι`, every fibre `l t` of a disintegration of `volume` along `J` satisfies
`l t (x₀ + g R^ι) ≤ ζ_R(m) · Δ(g)⁻¹ · Δ(g)^#ι`. -/
theorem IsDisintegration.measure_residueClass_le_submoduleZeta {ι : Type*} [Fintype ι]
    [DecidableEq ι] (R : Subring A) (hRv : R.IsValuationPair)
    (hR : IsCompact (R : Set A)) (hμ : volume (R : Set A) = 1)
    (hRstar : ∀ r ∈ R, star r ∈ R)
    (hτR : P.τ ∈ R) (hδR : (P.δ : A) ∈ R) (hδinvR : (↑P.δ⁻¹ : A) ∈ R)
    (hψstar : ∀ z, P.ψ (z + star z) = 1) (hψR : ∀ r ∈ R, P.ψ r = 1)
    (hdual : ∀ a, (∀ r ∈ R, P.ψ (a * r) = 1) → a ∈ R)
    {J : Matrix ι ι A} (hJ : J.IsHermitian) {K : Matrix ι ι A}
    (hKR : ∀ i j, K i j ∈ R) (hJK : J * K = 1)
    {l : skewAdjoint A → Measure (ι → A)} (hl : P.IsDisintegration J volume l)
    (g : Aˣ) (x₀ : ι → A) (t : skewAdjoint A) {m : ℕ} (hm : 2 * m + 1 ≤ Fintype.card ι) :
    l t (R.residueClass g x₀) ≤
      Module.submoduleZeta R R m *
        ((distribHaarChar A g : ℝ≥0∞)⁻¹ * (distribHaarChar A g : ℝ≥0∞) ^ Fintype.card ι) := by
  have := P.isAddHaarMeasure_volume
  have hmp : MeasurePreserving (fun p : skewAdjoint A × skewAdjoint A ↦
      P.τ * ↑P.δ⁻¹ * (p.1 : A) + (p.2 : A)) (P.ν.prod P.ν) volume :=
    ⟨((measurable_subtypeVal.comp measurable_fst).const_mul _).add
      (measurable_subtypeVal.comp measurable_snd), P.map_prod_ν⟩
  exact (hl.measure_residueClass_le_lintegral R hR hμ hRstar hτR hδR hδinvR hψstar hψR hdual hJ
    g x₀ t).trans (R.lintegral_enorm_classGaussSum_le_submoduleZeta P.ψ P.τ J g x₀
      (↑P.δ⁻¹ * (t : A)) volume hRv hR hμ hRstar P.continuous_ψ hψstar hdual P.τ_add_star hJ hKR
      hJK (R.mul_mem hτR hδinvR) hmp hm)

/-- **Deviation of `l t (R^ι)` from `1` at integral `t`.** If `J` and its inverse `K` have entries
in `R`, `t ∈ R` is integral, and `2 * m + 1 ≤ #ι`, then
`1 + ‖(l t (R.residueClass 1 0)).toReal - 1‖ₑ ≤ ζ_R(m)`. -/
theorem IsDisintegration.one_add_enorm_measure_intVectors_sub_one_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] (R : Subring A) (hRv : R.IsValuationPair)
    (hR : IsCompact (R : Set A)) (hμ : volume (R : Set A) = 1)
    (hRstar : ∀ r ∈ R, star r ∈ R)
    (hτR : P.τ ∈ R) (hδR : (P.δ : A) ∈ R) (hδinvR : (↑P.δ⁻¹ : A) ∈ R)
    (hψstar : ∀ z, P.ψ (z + star z) = 1) (hψR : ∀ r ∈ R, P.ψ r = 1)
    (hdual : ∀ a, (∀ r ∈ R, P.ψ (a * r) = 1) → a ∈ R)
    {J : Matrix ι ι A} (hJ : J.IsHermitian) (hJR : ∀ i j, J i j ∈ R)
    {K : Matrix ι ι A} (hKR : ∀ i j, K i j ∈ R) (hJK : J * K = 1)
    {l : skewAdjoint A → Measure (ι → A)} (hl : P.IsDisintegration J volume l)
    {t : skewAdjoint A} (htR : (t : A) ∈ R) {m : ℕ} (hm : 2 * m + 1 ≤ Fintype.card ι) :
    1 + ‖(l t (R.residueClass 1 0)).toReal - 1‖ₑ ≤ Module.submoduleZeta R R m := by
  have := P.isAddHaarMeasure_volume
  by_cases hζ : Module.submoduleZeta R R m = ⊤
  · rw [hζ]; exact le_top
  let G : skewAdjoint A → ℂ :=
    fun b ↦ R.classGaussSum volume P.ψ P.τ J 1 0 (↑P.δ⁻¹ * (t : A)) (b : A)
  have hmp : MeasurePreserving (fun p : skewAdjoint A × skewAdjoint A ↦
      P.τ * ↑P.δ⁻¹ * (p.1 : A) + (p.2 : A)) (P.ν.prod P.ν) volume :=
    ⟨((measurable_subtypeVal.comp measurable_fst).const_mul _).add
      (measurable_subtypeVal.comp measurable_snd), P.map_prod_ν⟩
  have hzeta_bound : ∫⁻ b : skewAdjoint A, ‖G b‖ₑ ∂P.ν ≤ Module.submoduleZeta R R m := by
    simpa [G] using R.lintegral_enorm_classGaussSum_le_submoduleZeta P.ψ P.τ J 1 0
      (↑P.δ⁻¹ * (t : A)) volume hRv hR hμ hRstar P.continuous_ψ hψstar hdual P.τ_add_star hJ hKR
      hJK (R.mul_mem hτR hδinvR) hmp hm
  have hcont : Continuous G :=
    (R.continuous_classGaussSum volume P.ψ P.τ J 1 0 hR P.continuous_ψ).comp
      (continuous_const.prodMk continuous_subtypeVal)
  have hint : Integrable G P.ν :=
    ⟨hcont.aestronglyMeasurable, hzeta_bound.trans_lt (lt_top_iff_ne_top.mpr hζ)⟩
  set S : Set (skewAdjoint A) := {b : skewAdjoint A | (b : A) ∈ R}
  have hS_meas : MeasurableSet S := hR.isClosed.preimage continuous_subtypeVal |>.measurableSet
  have hS_one : P.ν S = 1 := P.ν_skewAdjoint_inter_eq_one R hμ hRstar hτR hδR hδinvR
  -- On `S`, every integrand `P.ψ (P.τ * b * (x* J x - δ⁻¹ t))` equals `1`, so `G b = 1`.
  have hG_on_S : ∀ b ∈ S, G b = 1 := by
    intro b hb
    dsimp only [G]
    rw [Subring.classGaussSum_def]
    have hconst : ∀ x ∈ R.residueClass 1 (0 : ι → A),
        (P.ψ (P.τ * (b : A) * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * (t : A))) : ℂ) = 1 := by
      intro x hx
      have hxR : ∀ i, x i ∈ R := fun i ↦ by
        rw [Subring.mem_residueClass] at hx
        simpa using hx i
      have hquadR : star x ⬝ᵥ J *ᵥ x ∈ R := by
        rw [dotProduct]
        refine R.sum_mem fun i _ ↦ R.mul_mem (hRstar _ (hxR i)) ?_
        rw [Matrix.mulVec, dotProduct]
        exact R.sum_mem fun j _ ↦ R.mul_mem (hJR i j) (hxR j)
      have hargR : P.τ * (b : A) * (star x ⬝ᵥ J *ᵥ x - ↑P.δ⁻¹ * (t : A)) ∈ R :=
        R.mul_mem (R.mul_mem hτR hb) (R.sub_mem hquadR (R.mul_mem hδinvR htR))
      rw [hψR _ hargR, Circle.coe_one]
    rw [setIntegral_congr_fun (R.isCompact_residueClass hR 1 0).isClosed.measurableSet hconst,
      setIntegral_const, Complex.real_smul]
    have hvol :
        (Measure.pi fun _ : ι ↦ (volume : Measure A)) (R.residueClass 1 (0 : ι → A)) = 1 := by
      simpa using R.measure_residueClass_of_measure_eq_one (ι := ι) volume hμ 1 0
    simp [Measure.real_def, hvol]
  -- Split `∫ G ∂P.ν = ∫_S G + ∫_{Sᶜ} G = 1 + ∫_{Sᶜ} G`.
  have hint_S : ∫ b in S, G b ∂P.ν = 1 := by
    rw [setIntegral_congr_fun hS_meas hG_on_S, setIntegral_const, Complex.real_smul]
    simp [Measure.real_def, hS_one]
  have hsub_eq : (((l t (R.residueClass 1 0)).toReal - 1 : ℝ) : ℂ) = ∫ b in Sᶜ, G b ∂P.ν := by
    have hfull := hl.integral_classGaussSum R hR hμ hRstar hτR hδR hδinvR hψstar hψR hdual hJ
      1 0 t hint
    have hsplit := (integral_add_compl hS_meas hint).symm
    rw [hfull, hint_S] at hsplit
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    exact (eq_sub_of_add_eq' hsplit.symm).symm
  have hlint_S : ∫⁻ b in S, ‖G b‖ₑ ∂P.ν = 1 := by
    calc ∫⁻ b in S, ‖G b‖ₑ ∂P.ν
        = ∫⁻ _ in S, (1 : ℝ≥0∞) ∂P.ν :=
          setLIntegral_congr_fun hS_meas fun b hb ↦ by rw [hG_on_S b hb, eNorm_one]
      _ = 1 := by rw [setLIntegral_const, one_mul, hS_one]
  calc 1 + ‖(l t (R.residueClass 1 0)).toReal - 1‖ₑ
      = 1 + ‖(((l t (R.residueClass 1 0)).toReal - 1 : ℝ) : ℂ)‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
    _ = ∫⁻ b in S, ‖G b‖ₑ ∂P.ν + ‖∫ b in Sᶜ, G b ∂P.ν‖ₑ := by rw [hlint_S, hsub_eq]
    _ ≤ ∫⁻ b in S, ‖G b‖ₑ ∂P.ν + ∫⁻ b in Sᶜ, ‖G b‖ₑ ∂P.ν := by
        gcongr; exact eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ b : skewAdjoint A, ‖G b‖ₑ ∂P.ν := lintegral_add_compl _ hS_meas
    _ ≤ Module.submoduleZeta R R m := hzeta_bound

end DisintegrationDensity

end TauCeti.HermitianPlace
