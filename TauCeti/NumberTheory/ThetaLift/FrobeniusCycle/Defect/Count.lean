/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Defect.PowerPacking
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Measure
import Mathlib.GroupTheory.Complement
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.ParahoricIndex
import TauCeti.MeasureTheory.Measure.Lebesgue.DegreeSlab
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Defect.Detection

/-!
# Dimension bounds for forms of bounded defect

Let `T` be a Frobenius cycle over a field `K` of characteristic `T.p`, with `P = T.P` and
`q = T.q = P ^ N`. For `a' = a + 1` and `t ≥ 2 * (k + 1)`, let
`S = T.defectConditions k n a a' ⊥ (3 * t)` be the space of forms of degree `n` in each letter
whose translates by the two-block Levi subgroup `L = leviSubgroup (twoBlockLabel a') W` vanish at
every exponent of defect above `3 * t` along `(a, a')` at some letter.

Packing `m ^ (k * N)` forms from `S` (for `m = q ^ j`) via `powerPacking` and applying the
least-height detection bound (`finrank_le_card_mul_card_of_defect_support`) bounds
`Module.finrank K S * m ^ (k * N)` by the lower-Iwahori relative index in `L` times the number of
`m⁻¹ ℤ ^ (k * N)` lattice points in a shifted defect cone cut by a degree slab
(`finrank_defectConditions_mul_pow_le`). Sending `j → ∞` yields the volume bound
`exists_finrank_defectConditions_le_volume`. Comparing the two-block parahoric index times the
Levi flag index against the complete flag index (`iwahori (Fin k)ᵒᵈ W`), canceling the Pieri share
(`index_iwahori_mul_volume_real_defectCone_inter_degreeSlab`), and applying the degree-slab volume
bound (`volume_real_degreeSlab_le_choose_pow`) yields `index_mul_finrank_defectConditions_le`.

## Main results

* `TauCeti.FrobeniusCycle.finrank_defectConditions_mul_pow_le`: finite-scale lattice-point bound
  on `Module.finrank K (T.defectConditions k n a a' ⊥ (3 * t)) * m ^ (k * N)`.
* `TauCeti.FrobeniusCycle.exists_finrank_defectConditions_le_volume`: volume bound by Levi flag
  index times the volume of `T.defectCone a 0 ∩ degreeSlab k D`.
* `TauCeti.FrobeniusCycle.index_mul_finrank_defectConditions_le`: in large degree, the two-block
  parahoric index times the dimension of `T.defectConditions k n a a' ⊥ (3 * t)` is at most
  `(1 + θ) * Fintype.card (Exponent N k n)`.

## Provenance

Adapted from `New.FrobeniusCycle.finrank_defectConditions_mul_pow_le`,
`New.FrobeniusCycle.exists_finrank_defectConditions_le_volume`, and
`New.FrobeniusCycle.index_mul_finrank_defectConditions_le` in
`New/UpperBound/ElementaryDivisors/DefectCount.lean` of [lsernau/grh-lean][short-proof]
(Apache 2.0, Copyright 2026 Anthropic, PBC, commit `72fead102f663d5c7a407964a13dc0cf9d977207`).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/DefectCount.lean
-/

public section

open Filter Finset Finsupp IsLocalRing MeasureTheory Module MvPolynomial Set Subgroup
open TauCeti.GeneralLinear
open scoped Pointwise

namespace TauCeti.FrobeniusCycle

variable {W K : Type*} [CommRing W] [IsLocalRing W] [Field K] {N k : ℕ}
  (T : FrobeniusCycle W K N)

/-- Finite-scale lattice-point bound for forms of bounded defect: for `m = T.q ^ j`, `a' = a + 1`,
`2 * (k + 1) ≤ t`, and a nonnegative integral shift vector `σ ∈ T.defectCone a (-1)`,
`Module.finrank K (T.defectConditions k n a a' ⊥ (3 * t)) * m ^ (k * N)` is at most the relative
index of the lower Iwahori in the two-block Levi subgroup times the number of `m⁻¹ ℤ`-lattice
points in `T.defectCone a 0 ∩ degreeSlab k D`, where `D s = n + k + 1 + ∑ b, (4 * t • σ) (b, s)`.
-/
theorem finrank_defectConditions_mul_pow_le [CharP K T.p] {a a' : Fin k} (ha : a.val + 1 = a'.val)
    (n : ℕ) {t : ℕ} (ht : 2 * (k + 1) ≤ t) {m j : ℕ} (hm : m = T.q ^ j)
    {σ : Fin k × ZMod N → ℝ} (hσ_cone : σ ∈ T.defectCone a (-1)) (hσ_nonneg : 0 ≤ σ)
    (hσ_int : ∀ x : Fin k × ZMod N, ∃ z : ℤ, σ x = z) {D : ZMod N → ℝ}
    (hD : D = fun s : ZMod N ↦ (n + k + 1 : ℝ) + ∑ b : Fin k, ((4 * t : ℝ) • σ) (b, s)) :
    letI := T.neZero
    Module.finrank K (T.defectConditions k n a a' ⊥ (3 * t)) * m ^ Fintype.card (Fin k × ZMod N) ≤
      (parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W)).relIndex
          (leviSubgroup (twoBlockLabel (k := k) a') W) *
        Nat.card ↥((T.defectCone a 0 ∩ degreeSlab k D) ∩ (m : ℝ)⁻¹ •
          (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k × ZMod N))) :
            Set (Fin k × ZMod N → ℝ))) := by
  classical
  let := T.neZero
  have : Finite (W ⧸ maximalIdeal W) := T.finite_residueField
  have hm_pos : 0 < m := hm ▸ pow_pos (zero_lt_one.trans T.one_lt_q) j
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hw : T.w = 0 := (pow_eq_zero_iff two_ne_zero).mp (T.w_sq.trans (CharP.cast_eq_zero K T.p))
  set L := leviSubgroup (twoBlockLabel (k := k) a') W
  set H := (parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W)).subgroupOf L
  obtain ⟨R, hR, -⟩ := H.exists_isComplement_right 1
  have : Fintype R := hR.finite_right.fintype
  set Λ : Set (Fin k × ZMod N → ℝ) := (T.defectCone a 0 ∩ degreeSlab k D) ∩ (m : ℝ)⁻¹ •
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k × ZMod N))) : Set (Fin k × ZMod N → ℝ))
  have hΛ_fin : Λ.Finite :=
    (ZSpan.setFinite_inter _ ((isBounded_degreeSlab k D).subset inter_subset_right)).subset
      (inf_le_inf_left _ (ZSpan.smul _ (inv_ne_zero hm_ne)).le)
  let expAt (y : Fin k × ZMod N → ℝ) : Fin k × ZMod N →₀ ℕ :=
    equivFunOnFinite.symm fun z ↦ ⌊(y z - 4 * t * σ z) * m⌋₊
  set S := T.defectConditions k n a a' ⊥ (3 * t)
  let pack : ((Fin k × ZMod N → Fin m) → S) →ₗ[K] MvPolynomial (Fin k × ZMod N) K :=
    powerPacking a n m ∘ₗ S.subtype.compLeft _
  have hrep : ∀ g : L, ∃ (r : R) (b : GL (Fin k) W),
      b ∈ parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W) ∧
      (g : GL (Fin k) W) = b * (r.val : GL (Fin k) W) := fun g ↦ by
    obtain ⟨⟨b, r⟩, hbr⟩ := hR.2 g
    exact ⟨r, b.val, Subgroup.mem_subgroupOf.mp b.property, congrArg Subtype.val hbr.symm⟩
  have hbound := T.finrank_le_card_mul_card_of_defect_support hw (twoBlockLabel a')
    (fun r : R ↦ r.val) hrep pack
    ((powerPacking_injective a n m).comp (Function.Injective.comp_left Subtype.val_injective))
    (hΛ_fin.toFinset.image expAt) fun F r α hα _ hdef ↦ ?_
  · have hdim : Module.finrank K ((Fin k × ZMod N → Fin m) → S) =
        Module.finrank K S * m ^ Fintype.card (Fin k × ZMod N) := by
      simp [Module.finrank_pi_fintype, mul_comm]
    have hRcard : Fintype.card R =
        (parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W)).relIndex L := by
      rw [← Nat.card_eq_fintype_card, hR.card_right, relIndex]
    rw [hdim, hRcard] at hbound
    exact hbound.trans (Nat.mul_le_mul_left _ <| by
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card Λ hΛ_fin]; exact Finset.card_image_le)
  · have hcone := T.div_mem_defectCone_inter_degreeSlab ha hm (by exact_mod_cast ht)
      (fun v ↦ (F v).property) r.val.property hα hdef
    have hlat : (4 * t : ℝ) • σ + (fun y : Fin k × ZMod N ↦ (α y : ℝ) / m) ∈ Λ := by
      refine ⟨by simpa only [hD] using
          T.smul_add_mem_defectCone_inter_degreeSlab (by positivity) hσ_cone hσ_nonneg hcone,
        BoxIntegral.unitPartition.mem_smul_span_iff.mpr fun y ↦ ?_⟩
      obtain ⟨z, hz⟩ := hσ_int y
      exact ⟨m * (4 * t * z) + α y, by simp [hz]; field_simp [hm_ne]⟩
    refine Finset.mem_image.mpr ⟨_, hΛ_fin.mem_toFinset.mpr hlat, ?_⟩
    ext z
    simp [expAt, hm_ne]

/-- Dimension bound by flags and defect-cone volume: there exist degrees
`D s ∈ [1, n + 4 * t * P ^ (2 * a')]` such that the dimension of
`T.defectConditions k n a a' ⊥ (3 * t)` is at most the lower-Iwahori relative index in the
two-block Levi subgroup times `volume.real (T.defectCone a 0 ∩ degreeSlab k D)`. -/
theorem exists_finrank_defectConditions_le_volume [CharP K T.p] {a a' : Fin k}
    (ha : a.val + 1 = a'.val) (n : ℕ) {t : ℕ} (ht : 2 * (k + 1) ≤ t) :
    letI := T.neZero
    ∃ D : ZMod N → ℝ,
      (∀ s : ZMod N, D s ∈ Set.Icc (1 : ℝ) (n + 4 * t * (T.P : ℝ) ^ (2 * a'.val))) ∧
      (Module.finrank K (T.defectConditions k n a a' ⊥ (3 * t)) : ℝ) ≤
        ((parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W)).relIndex
            (leviSubgroup (twoBlockLabel (k := k) a') W) : ℝ) *
          volume.real (T.defectCone a 0 ∩ degreeSlab k D) := by
  let := T.neZero
  obtain ⟨σ, hσ_cone, hσ_nonneg, hσ_int, hσ_le⟩ := T.exists_mem_defectCone_sum_le a
  let D (s : ZMod N) : ℝ := n + k + 1 + ∑ b : Fin k, ((4 * t : ℝ) • σ) (b, s)
  refine ⟨D, fun s ↦ ?_, ?_⟩
  · have hshift : 4 * (t : ℝ) * ∑ b : Fin k, σ (b, s) ≤ 4 * t * ((T.P : ℝ) ^ (2 * a'.val) - 1) := by
      rw [← ha]
      exact mul_le_mul_of_nonneg_left (hσ_le s) (by positivity)
    have hnonneg : 0 ≤ 4 * (t : ℝ) * ∑ b : Fin k, σ (b, s) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ ↦ hσ_nonneg (b, s))
    have ht_real : (2 * (k + 1) : ℝ) ≤ t := by exact_mod_cast ht
    simp only [D, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Set.mem_Icc]
    constructor <;> linarith
  · set Y : Set (Fin k × ZMod N → ℝ) := T.defectCone a 0 ∩ degreeSlab k D
    have hY : Y = {β : Fin k × ZMod N → ℝ |
        (∀ (i : ZMod N) (b b' : Fin k), b.val + 1 = b'.val →
          ∑ x, T.defectWeight b b' i x * β x ≤ if b = a then 0 else 0) ∧
        (∀ x, 0 ≤ β x) ∧
        (∀ s : ZMod N, ∑ b : Fin k, β (b, s) ∈ Set.Icc (D s - 1) (D s))} := by
      ext β; simp [Y, mem_defectCone, mem_degreeSlab, dotProduct, Pi.le_def]
    have hmeas : MeasurableSet Y := by rw [hY]; measurability
    have hfrontier : volume (frontier Y) = 0 :=
      (T.convex_defectCone_inter_degreeSlab a 0 D).addHaar_frontier _
    have hlimit := Filter.Tendsto.const_mul
      ((parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W)).relIndex
        (leviSubgroup (twoBlockLabel (k := k) a') W) : ℝ)
      (tendsto_card_div_pow_atTop_volume Y ((isBounded_degreeSlab k D).subset inter_subset_right)
        hmeas hfrontier)
    refine ge_of_tendsto_of_frequently hlimit
      (frequently_atTop'.mpr fun j ↦ ⟨T.q ^ j, j.lt_pow_self T.one_lt_q, ?_⟩)
    have hq_pos : (0 : ℝ) < (T.q ^ j : ℕ) := by
      exact_mod_cast pow_pos (zero_lt_one.trans T.one_lt_q) j
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos hq_pos _), ← Nat.cast_pow, ← Nat.cast_mul,
      ← Nat.cast_mul, Nat.cast_le]
    exact T.finrank_defectConditions_mul_pow_le ha n ht rfl hσ_cone hσ_nonneg hσ_int rfl

/-- In large degree, the index of the two-block parahoric subgroup times the dimension of the
forms of bounded defect is at most `(1 + θ)` times the number of exponents. -/
theorem index_mul_finrank_defectConditions_le [CharP K T.p] {a a' : Fin k}
    (ha : a.val + 1 = a'.val) {n t : ℕ} {θ : ℝ} (hn : 0 < n) (ht : 2 * (k + 1) ≤ t)
    (hθ : θ ≤ 1) (hlarge : 8 * (N : ℝ) * k * t * (T.P : ℝ) ^ (2 * a'.val) ≤ θ * n) :
    letI := T.neZero
    ((parahoricSubgroup (twoBlockLabel (k := k) a') (maximalIdeal W)).index : ℝ) *
        (Module.finrank K (T.defectConditions k n a a' ⊥ (3 * t)) : ℝ) ≤
      (1 + θ) * (Fintype.card (Exponent N k n) : ℝ) := by
  let := T.neZero
  have : Finite (W ⧸ maximalIdeal W) := T.finite_residueField
  obtain ⟨D, hD, hflags⟩ := T.exists_finrank_defectConditions_le_volume ha n ht
  have hiwahori_le : parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W) ≤
      parahoricSubgroup (twoBlockLabel (k := k) a') (maximalIdeal W) :=
    parahoricSubgroup_le_of_lt_imp_lt (fun i j hij ↦ by
      rw [twoBlockLabel_lt_iff] at hij; exact Fin.lt_def.mpr (hij.1.trans_le hij.2))
      (maximalIdeal W)
  have hindex_eq : parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W) =
      iwahori (Fin k)ᵒᵈ W :=
    parahoricSubgroup_toDual_eq_upperTriangularCongruenceSubgroup (m := (Fin k)ᵒᵈ)
      (maximalIdeal W)
  have hindex_mul :
      ((parahoricSubgroup (twoBlockLabel (k := k) a') (maximalIdeal W)).index : ℝ) *
        ((parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W)).relIndex
          (leviSubgroup (twoBlockLabel (k := k) a') W) : ℝ) ≤
      ((iwahori (Fin k)ᵒᵈ W).index : ℝ) := by
    rw [← Nat.cast_mul, ← hindex_eq, Nat.cast_le]
    calc _ ≤ (parahoricSubgroup (twoBlockLabel (k := k) a') (maximalIdeal W)).index *
            (parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W)).relIndex
              (parahoricSubgroup (twoBlockLabel (k := k) a') (maximalIdeal W)) :=
          Nat.mul_le_mul_left _ (Subgroup.relIndex_le_of_le_right
            (leviSubgroup_le_parahoricSubgroup _ _) Subgroup.index_ne_zero_of_finite)
      _ = (parahoricSubgroup (id : Fin k → Fin k) (maximalIdeal W)).index := by
          rw [mul_comm, Subgroup.relIndex_mul_index hiwahori_le]
  obtain _ | k' := k
  · exact a.elim0
  set A : ℝ := 4 * t * (T.P : ℝ) ^ (2 * a'.val)
  have hsmall : 2 * (Fintype.card (ZMod N) : ℝ) * k' * A ≤ θ * n := by
    rw [ZMod.card]
    have hk' : (k' : ℝ) ≤ (k' + 1 : ℕ) := by exact_mod_cast Nat.le_succ k'
    have hmul : 2 * (N : ℝ) * k' * A ≤ 2 * (N : ℝ) * ((k' + 1 : ℕ) : ℝ) * A := by gcongr
    linarith [hlarge]
  calc ((parahoricSubgroup (twoBlockLabel (k := k' + 1) a') (maximalIdeal W)).index : ℝ) *
          (Module.finrank K (T.defectConditions (k' + 1) n a a' ⊥ (3 * t)) : ℝ)
      ≤ (((parahoricSubgroup (twoBlockLabel (k := k' + 1) a') (maximalIdeal W)).index : ℝ) *
          ((parahoricSubgroup (id : Fin (k' + 1) → Fin (k' + 1)) (maximalIdeal W)).relIndex
            (leviSubgroup (twoBlockLabel (k := k' + 1) a') W) : ℝ)) *
          volume.real (T.defectCone a 0 ∩ degreeSlab (k' + 1) D) := by
        rw [mul_assoc]; gcongr
    _ ≤ ((iwahori (Fin (k' + 1))ᵒᵈ W).index : ℝ) *
          volume.real (T.defectCone a 0 ∩ degreeSlab (k' + 1) D) := by gcongr
    _ = volume.real (degreeSlab (k' + 1) D) :=
        T.index_iwahori_mul_volume_real_defectCone_inter_degreeSlab a D
    _ ≤ (1 + θ) * ((n + k').choose k' : ℝ) ^ Fintype.card (ZMod N) :=
        volume_real_degreeSlab_le_choose_pow hn (by positivity) hθ (fun s ↦ (hD s).2) hsmall
    _ = (1 + θ) * (Fintype.card (Exponent N (k' + 1) n) : ℝ) := by
        rw [card_exponent, ZMod.card, Nat.cast_pow]

end TauCeti.FrobeniusCycle
