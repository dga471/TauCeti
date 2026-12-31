/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Lagrangian.SplitPlace
import TauCeti.Analysis.Real.FiniteMaximumPrinciple
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel
import TauCeti.NumberTheory.NumberField.CMField.Split.PlaceAvoidance
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Projection
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Invariant functionals dominated by the zero terms vanish

Let `E` be a CM field with Weil data, `S` and `T` framed hermitian spaces of ranks `2 p > 0` and
`m > 2 p`, and `ℓ` a continuous linear functional on the data of `Hom(S, T)` invariant under the
group of `T`. If the zero terms `ev_Λ` along the Lagrangians `Λ` of `S` are summable and
`g ↦ |ℓ(ω(g, 1) f)| - ∑_Λ |ev_Λ(ω(g, 1) vac)|` is bounded above for every `f`, then `ℓ = 0`.

The proof works at a split place `w` where the data are vacua: the Hecke transfer bounds
`|λ| |ℓ(ω(g, 1) f)|` by `∑_U |c_U| |ℓ(ω(g r_U, 1) f)|`, while the zero terms satisfy the same
relation with equality, so the maximum principle gives
`|ℓ(ω(g, 1) f)| ≤ ∑_Λ |ev_Λ(ω(g, 1) vac)|`. This bound does not depend on `f`, so scaling `f`
forces `ℓ(f) = 0` on the polynomial translates of the vacuum, which span.

## Main results

* `TauCeti.WeilData.norm_apply_splitWeilRep_le_tsum_norm_zeroTerm`: the bound at a split place.
* `TauCeti.WeilData.eq_zero_of_bddAbove_norm_sub_tsum_norm_zeroTerm`: invariant functionals
  dominated by the zero terms vanish.

## Attribution

Adapted from `New.SiegelWeil.eq_zero_of_le_tsum_zeroTerm` and
`New.SiegelWeil.sum_norm_mul_norm_zeroTerm_le` in
`src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open IsLocalRing Module NumberField NumberField.FiniteAdeleRing
open TauCeti TauCeti.WeilData TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.ReproducingModel TauCeti.FramedHermitianSpace
open scoped WithZero NumberField NumberField.AdeleRing ComplexOrder

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {Φ : CMType E}
  (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {w : HeightOneSpectrum (𝓞 E)}

local notation3 "𝔽_w" => ResidueField (w.adicCompletionIntegers E)
local notation3 "q_w" => Nat.card (𝓞 E ⧸ w.asIdeal)

section ZeroTerm

variable {V : FramedHermitianSpace E s} (T : FramedHermitianSpace E s')
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)

include hθ in
/-- The norms of the zero terms of the vacuum satisfy the Hecke transfer with equality:
`∑_U |c_U| |ev_Λ(ω(g r_U, 1) vac)| = |λ| |ev_Λ(ω(g, 1) vac)|`, for the weights `c_U` and the
scalar `λ` of `qPochhammer_mul_apply_splitWeilRep_eq_sum`. -/
theorem sum_norm_mul_norm_zeroTerm_eq [Fintype (Submodule 𝔽_w (n → 𝔽_w))] {p k : ℕ}
    (hn : Fintype.card n = 2 * p) (hk : Fintype.card n' = 2 * p + k) (hw : w.conjPlace ≠ w)
    (ha : (ofNormOneHom (normOneAutomorphicRestriction W.υ ^ p)).conductorExponent w = 0)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π)
    {γ : Submodule 𝔽_w (n → 𝔽_w) → GL n (w.adicCompletion E)}
    (hγ : ∀ U, ∃ A B : Matrix n n (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    {L : Submodule E (n → E)} (hL : V.gram.IsLagrangian L) (g : adelicUnitaryGroup E s) :
    ∑ U : Submodule 𝔽_w (n → 𝔽_w), ‖qPochhammer (-(q_w : ℂ) ^ p) (q_w : ℂ) k *
      ((-(-(q_w : ℂ) ^ p * (q_w : ℂ) ^ k / W.splitPlaceCharacter 1 (Fintype.card n') w π)) ^
        finrank 𝔽_w U * (q_w : ℂ) ^ (finrank 𝔽_w U).choose 2)‖ *
      ‖hL.zeroTerm T W θ (W.splitWeilRep s s' h₄ h₇ (g * adelicUnitaryGroup.ofFinite E s
        (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw (γ U)⁻¹), 1)
          (W.dataVacuum (pairSigns s' s)))‖ =
      ‖qPochhammer (-1) (q_w : ℂ) (Fintype.card n')‖ *
        ‖hL.zeroTerm T W θ (W.splitWeilRep s s' h₄ h₇ (g, 1) (W.dataVacuum (pairSigns s' s)))‖ := by
  obtain ⟨v, hv⟩ := W.exists_zeroTerm_splitWeilRep_ofSplitPlace_dataVacuum_eq h₄ h₇ hL T hθ hw
    hϖ hπ hγ g
  choose ρ hρ0 hρ using hv
  set β : ℂ := (W.splitPlaceCharacter 1 (Fintype.card n') w π : ℂ) with hβd
  have hβ : β ≠ 0 := Units.ne_zero _
  set t : Submodule 𝔽_w (n → 𝔽_w) → ℝ := fun U ↦ ((q_w : ℝ) ^ (p + k)) ^ finrank 𝔽_w U *
    (q_w : ℝ) ^ (finrank 𝔽_w U).choose 2 * ρ U
  have ht (U) : 0 ≤ t U := mul_nonneg (by positivity) (hρ0 U)
  have hct (U : Submodule 𝔽_w (n → 𝔽_w)) : qPochhammer (-(q_w : ℂ) ^ p) (q_w : ℂ) k *
      ((-(-(q_w : ℂ) ^ p * (q_w : ℂ) ^ k / β)) ^ finrank 𝔽_w U *
        (q_w : ℂ) ^ (finrank 𝔽_w U).choose 2) * (β ^ finrank 𝔽_w U * (ρ U * v)) =
        (t U : ℂ) * (qPochhammer (-(q_w : ℂ) ^ p) (q_w : ℂ) k * v) := by
    have hb : β ^ finrank 𝔽_w U * β⁻¹ ^ finrank 𝔽_w U = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hβ, one_pow]
    simp only [t]
    push_cast
    linear_combination (qPochhammer (-(q_w : ℂ) ^ p) (q_w : ℂ) k *
      ((q_w : ℂ) ^ p * (q_w : ℂ) ^ k) ^ finrank 𝔽_w U * (q_w : ℂ) ^ (finrank 𝔽_w U).choose 2 *
        ρ U * v) * hb
  rw [← norm_mul, W.qPochhammer_mul_apply_splitWeilRep_eq_sum h₄ h₇ hn hk hw ha hϖ hπ hγ
    (hL.zeroTerm_splitWeilRep_one_left T W hθ h₄ h₇) W.projOn_dataVacuum g]
  simp_rw [← norm_mul, hρ, ← hβd, hct, ← Finset.sum_mul, ← Complex.ofReal_sum]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun U _ ↦ ht U), Finset.sum_mul]

include hθ in
/-- **The bound at a split place.** Let `w` be a place different from its conjugate where
`normOneAutomorphicRestriction W.υ ^ p` is unramified, let `ℓ` be a `G(T)`-invariant functional,
and let `f` be a vacuum at `w`. Suppose that the zero terms of the translates `ω(g, 1) vac` are
summable and that `|ℓ(ω(·, 1) f)| - ∑_Λ |ev_Λ(ω(·, 1) vac)|` is bounded above. Then
`|ℓ(ω(g, 1) f)| ≤ ∑_Λ |ev_Λ(ω(g, 1) vac)|`. -/
theorem norm_apply_splitWeilRep_le_tsum_norm_zeroTerm {p k : ℕ} (hn : Fintype.card n = 2 * p)
    (hp : 0 < p) (hk : Fintype.card n' = 2 * p + k) (hk0 : 0 < k) (hw : w.conjPlace ≠ w)
    (ha : (ofNormOneHom (normOneAutomorphicRestriction W.υ ^ p)).conductorExponent w = 0)
    {ℓ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hℓ : ∀ h f, ℓ (W.splitWeilRep s s' h₄ h₇ (1, h) f) = ℓ f)
    (hsum : ∀ g : adelicUnitaryGroup E s, Summable fun L : {L : Submodule E (n → E) //
      V.gram.IsLagrangian L} ↦ L.property.zeroTerm T W θ
        (W.splitWeilRep s s' h₄ h₇ (g, 1) (W.dataVacuum (pairSigns s' s))))
    {f : W.spaceOfData (pairSigns s' s)} (hf : W.projOn (pairSigns s' s) {w} f = f)
    (hbdd : BddAbove (Set.range fun g : adelicUnitaryGroup E s ↦
      ‖ℓ (W.splitWeilRep s s' h₄ h₇ (g, 1) f)‖ - ∑' L : {L : Submodule E (n → E) //
        V.gram.IsLagrangian L}, ‖L.property.zeroTerm T W θ (W.splitWeilRep s s' h₄ h₇ (g, 1)
          (W.dataVacuum (pairSigns s' s)))‖))
    (g : adelicUnitaryGroup E s) :
    ‖ℓ (W.splitWeilRep s s' h₄ h₇ (g, 1) f)‖ ≤ ∑' L : {L : Submodule E (n → E) //
        V.gram.IsLagrangian L}, ‖L.property.zeroTerm T W θ (W.splitWeilRep s s' h₄ h₇ (g, 1)
          (W.dataVacuum (pairSigns s' s)))‖ := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (w.adicCompletionIntegers E)
  let π := Units.mk0 (algebraMap _ (w.adicCompletion E) ϖ) (by simpa using hϖ.ne_zero)
  let _ : Fintype 𝔽_w := Fintype.ofFinite _
  let _ : Fintype (Submodule 𝔽_w (n → 𝔽_w)) := Fintype.ofFinite _
  choose γ A B hA using fun U ↦ HeckeRing.GLn.exists_generalLinearGroup_residueKer_eq
    (K := w.adicCompletion E) hϖ.not_isUnit (by simpa using hϖ.ne_zero) (ι := n) U
  have hγ (U) : ∃ A B : Matrix n n (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U :=
    ⟨A U, B U, hA U⟩
  set r : Submodule 𝔽_w (n → 𝔽_w) → adelicUnitaryGroup E s := fun U ↦
    adelicUnitaryGroup.ofFinite E s (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw (γ U)⁻¹)
  set c : Submodule 𝔽_w (n → 𝔽_w) → ℂ := fun U ↦ qPochhammer (-(q_w : ℂ) ^ p) (q_w : ℂ) k *
    ((-(-(q_w : ℂ) ^ p * (q_w : ℂ) ^ k / W.splitPlaceCharacter 1 (Fintype.card n') w π)) ^
      finrank 𝔽_w U * (q_w : ℂ) ^ (finrank 𝔽_w U).choose 2)
  set lam : ℂ := qPochhammer (-1) (q_w : ℂ) (Fintype.card n')
  have hl : ∑ U, ‖c U‖ < ‖lam‖ := W.sum_norm_qPochhammer_mul_lt_norm_qPochhammer hn hp hk hk0
    ((Valuation.irreducible_iff_isUniformizer Valued.v ϖ).mp hϖ)
  have hsup (g' : adelicUnitaryGroup E s) :
      ∑ U, ‖c U‖ * ∑' L : {L : Submodule E (n → E) // V.gram.IsLagrangian L},
        ‖L.property.zeroTerm T W θ (W.splitWeilRep s s' h₄ h₇ (g' * r U, 1)
          (W.dataVacuum (pairSigns s' s)))‖ = ‖lam‖ * ∑' L : {L : Submodule E (n → E) //
        V.gram.IsLagrangian L}, ‖L.property.zeroTerm T W θ (W.splitWeilRep s s' h₄ h₇ (g', 1)
          (W.dataVacuum (pairSigns s' s)))‖ := by
    simp only [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun U _ ↦ (hsum _).norm.mul_left _]
    exact tsum_congr fun L ↦ W.sum_norm_mul_norm_zeroTerm_eq h₄ h₇ T hθ hn hk hw ha hϖ (π := π)
      (Units.val_mk0 _).symm hγ L.property g'
  have hle (g' : adelicUnitaryGroup E s) : ‖lam‖ * ‖ℓ (W.splitWeilRep s s' h₄ h₇ (g', 1) f)‖ ≤
      ∑ U, ‖c U‖ * ‖ℓ (W.splitWeilRep s s' h₄ h₇ (g' * r U, 1) f)‖ := by
    rw [← norm_mul, W.qPochhammer_mul_apply_splitWeilRep_eq_sum h₄ h₇ hn hk hw ha hϖ (π := π)
      (Units.val_mk0 _).symm hγ hℓ hf]
    exact (norm_sum_le _ _).trans_eq (by simp only [c, r, norm_mul])
  have h := nonpos_of_mul_le_sum (s := Finset.univ) (r := fun U g' ↦ g' * r U)
    (fun _ _ ↦ norm_nonneg _) hl hbdd (fun g' ↦ by
      simp only [mul_sub, Finset.sum_sub_distrib, hsup]
      linarith [hle g']) g
  linarith

include hθ in
/-- **Invariant functionals dominated by the zero terms vanish.** Let `S` have rank `2 p > 0` and
`T` rank `m > 2 p`, and let `ℓ` be invariant under the group of `T`. If the zero terms are summable
over the Lagrangians of `S` and `g ↦ |ℓ(ω(g, 1) f)| - ∑_Λ |ev_Λ(ω(g, 1) vac)|` is bounded above
for every `f`, then `ℓ = 0`. -/
theorem eq_zero_of_bddAbove_norm_sub_tsum_norm_zeroTerm {p : ℕ} (hn : Fintype.card n = 2 * p)
    (hp : 0 < p) (hm : 2 * p < Fintype.card n') {ℓ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hℓ : ∀ h f, ℓ (W.splitWeilRep s s' h₄ h₇ (1, h) f) = ℓ f)
    (hsum : ∀ f, Summable fun L : {L : Submodule E (n → E) // V.gram.IsLagrangian L} ↦
      L.property.zeroTerm T W θ f)
    (hbdd : ∀ f, BddAbove (Set.range fun g : adelicUnitaryGroup E s ↦
      ‖ℓ (W.splitWeilRep s s' h₄ h₇ (g, 1) f)‖ - ∑' L : {L : Submodule E (n → E) //
        V.gram.IsLagrangian L}, ‖L.property.zeroTerm T W θ (W.splitWeilRep s s' h₄ h₇ (g, 1)
          (W.dataVacuum (pairSigns s' s)))‖))
    : ℓ = 0 := by
  classical
  refine ContinuousLinearMap.ext fun f ↦ ?_
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card n' = 2 * p + k := ⟨_, (Nat.add_sub_cancel' hm.le).symm⟩
  refine W.map_eq_zero_of_map_realIntegrated_polyVector_eq_zero (S := ∅)
    (by rw [projOn_empty, one_apply_eq_self]) fun P y _ ↦ ?_
  obtain ⟨w, hw, hy, ha⟩ : ∃ w : HeightOneSpectrum (𝓞 E), w.conjPlace ≠ w ∧
      y ∈ integralBox ({w} ∪ conjPlace ⁻¹' {w}) ∧
        (ofNormOneHom (normOneAutomorphicRestriction W.υ ^ p)).conductorExponent w = 0 := by
    have hint : ∀ᶠ v in Filter.cofinite, ∀ i, y i v ∈ v.adicCompletionIntegers E :=
      Filter.eventually_all.mpr fun i ↦ (y i).cofinite_mem_adicCompletionIntegers
    have hconj := (Function.Involutive.injective (f := conjPlace (E := E))
      conjPlace_conjPlace).tendsto_cofinite.eventually hint
    obtain ⟨w, hw, ⟨h₁, h₂⟩, h₃⟩ := ((Set.infinite_iff_frequently_cofinite.mp
      (TauCeti.NumberField.IsCMField.infinite_setOf_conjPlace_ne E)).and_eventually
        ((hint.and hconj).and (eventually_conductorExponent_eq_zero _))).exists
    refine ⟨w, hw, (mem_integralBox_iff_forall_mem _ _).mpr fun i v hv ↦ ?_, h₃⟩
    rcases hv with rfl | hv
    · exact h₁ i
    · obtain rfl : v = w.conjPlace := by rw [← hv.out, conjPlace_conjPlace]
      exact h₂ i
  set φ := W.realIntegrated (pairSigns s' s) (Fock.polyVector (Fock.blockSign (InfinitePlace E)
    (pairSigns s' s)) P) (W.finHeisenbergOp (pairSigns s' s) y (W.dataVacuum (pairSigns s' s)))
  have hφ : W.projOn (pairSigns s' s) {w} φ = φ := by
    rw [projOn_realIntegrated, projOn_finHeisenbergOp_dataVacuum, ite_eq_left_iff.mpr (absurd hy)]
  by_contra hne
  obtain ⟨a, ha'⟩ := NormedField.exists_lt_norm ℂ (∑' L : {L : Submodule E (n → E) //
    V.gram.IsLagrangian L}, ‖L.property.zeroTerm T W θ (W.splitWeilRep s s' h₄ h₇ (1, 1)
      (W.dataVacuum (pairSigns s' s)))‖)
  have h := W.norm_apply_splitWeilRep_le_tsum_norm_zeroTerm h₄ h₇ T hθ hn hp hk (by omega) hw ha
    hℓ (fun g ↦ hsum _) (f := (a / ℓ φ) • φ) (by rw [map_smul, hφ]) (hbdd _) 1
  simp only [Prod.mk_one_one, map_one, one_apply_eq_self, map_smul, smul_eq_mul,
    div_mul_cancel₀ _ hne] at h ha'
  linarith

end ZeroTerm

end TauCeti.WeilData
