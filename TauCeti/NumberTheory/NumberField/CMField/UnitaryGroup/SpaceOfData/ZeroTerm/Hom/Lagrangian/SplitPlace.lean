/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Lagrangian.SplitWeil
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.SplitPlace
import TauCeti.LinearAlgebra.Submodule.QPochhammer
import TauCeti.LinearAlgebra.Submodule.QPochhammer.NormBound
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.GeneralLinearGroup
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel

/-!
# The Hecke transfer at a split place, for invariant functionals and zero terms

Let `E` be a CM field with Weil data, `w` a place of `E` different from its conjugate, of norm `q`,
and `ω` the split Weil representation on the data of `Hom(S, T)`, for `S` of rank `2 p` and `T` of
rank `m = 2 p + k`. This file makes the Hecke transfer at `w` explicit for functionals invariant
under the group of `T`: on data that are vacua at `w`,
`λ · ℓ(ω(g, 1) f) = ∑_U c_U · ℓ(ω(g r_U, 1) f)`, where `U` runs over the subspaces of `𝔽_wⁿ`,
`r_U` are coset representatives at `w`, `λ = (-1; q)_m` and
`c_U = (-q ^ p; q)_k (q ^ p q ^ k / β) ^ dim U q ^ (dim U choose 2)` with `β` the character at `w`
of the trivial pair. For `k > 0` the weights satisfy `∑_U |c_U| < |λ|`. On the translates of the
vacuum by the `r_U`, the zero terms along a Lagrangian are `β ^ dim U` times nonnegative multiples
of one number.

## Main results

* `TauCeti.WeilData.qPochhammer_mul_apply_splitWeilRep_eq_sum`: the Hecke transfer for an invariant
  functional.
* `TauCeti.WeilData.sum_norm_qPochhammer_mul_lt_norm_qPochhammer`: the weights have total norm less
  than `|λ|`.
* `TauCeti.WeilData.exists_zeroTerm_splitWeilRep_ofSplitPlace_dataVacuum_eq`: the phases of the zero
  terms of the translated vacua.

## Attribution

Adapted from `New.SiegelWeil.sum_norm_transferWeight_lt`, `New.SiegelWeil.norm_transferWeight` and
`New.SiegelWeil.exists_zeroTerm_transferPoint_eq` in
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

/-- At a uniformizer `π`, the character at `w` of the pair for `υ₁ ^ p` and the rank `2 p` takes the
value `q ^ p`, where `q` is the norm of `w`. -/
theorem splitPlaceCharacter_normOneAutomorphicRestriction_pow (p : ℕ)
    {π : (w.adicCompletion E)ˣ}
    (hπ : (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E)) :
    (W.splitPlaceCharacter (normOneAutomorphicRestriction W.υ ^ p) (2 * p) w π : ℂ) =
      (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ^ p := by
  have hν (x) : ((normOneAutomorphicRestriction W.υ ^ p).val x : ℂ) =
      ((W.υ.normOneRestriction ^ p) x : ℂ) := by
    simp
  rw [W.splitPlaceCharacter_eq_frobeniusValue _ hν (2 * p) ⟨π, hπ⟩, frobeniusValue_def]
  have hsq := normOneRestriction_ideleDivConj_eq_sq W.υ
    (IdeleGroup.ofAdicCompletion (𝓞 E) E w π) (W.isSplitting.apply_conj _)
  have hsq' := congrArg (fun u : ℂˣ ↦ (u : ℂ)) hsq
  simp only [Circle.toUnits_apply, Units.val_mk0] at hsq'
  have hu : ((W.υ.finiteComponent w π : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hc : W.υ (IdeleGroup.ofAdicCompletion (𝓞 E) E w π : IdeleClassGroup (𝓞 E) E) =
      W.υ.finiteComponent w π := by
    rw [finiteComponent_apply]
    rfl
  rw [_root_.pow_apply, Circle.coe_pow, hsq', _root_.pow_apply, hc, w.natCard_quotient_eq_sqrt_sq,
    Units.val_pow_eq_pow_val]
  rw [Subtype.coe_mk, ← pow_mul, ← pow_mul, ← mul_pow, mul_inv_cancel₀ hu, one_pow, one_mul]

/-- At a uniformizer `π`, the character at `w` of the pair for the trivial character and the rank
`m` has norm `q ^ (m / 2)`, where `q` is the norm of `w`. -/
theorem norm_splitPlaceCharacter_one (m : ℕ) {π : (w.adicCompletion E)ˣ}
    (hπ : (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E)) :
    ‖(W.splitPlaceCharacter 1 m w π : ℂ)‖ = Real.sqrt (Nat.card (𝓞 E ⧸ w.asIdeal)) ^ m := by
  rw [W.splitPlaceCharacter_eq_frobeniusValue 1 (ν := 1) (fun _ ↦ by simp) m ⟨π, hπ⟩,
    frobeniusValue_one, norm_mul, norm_pow, norm_pow, norm_inv, finiteComponent_apply,
    W.isSplitting.norm_apply, inv_one, one_pow, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

omit [IsCMField E] in
/-- The image of an irreducible element of the integers of `E_w` is a uniformizer of `E_w`. -/
theorem isUniformizer_algebraMap_of_irreducible {ϖ : w.adicCompletionIntegers E}
    (hϖ : Irreducible ϖ) : (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer
      (algebraMap _ (w.adicCompletion E) ϖ) :=
  Valuation.isUniformizer_of_maximalIdeal_eq_span _
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ)

omit [IsCMField E] in
/-- The residue field of `E_w` has as many elements as the residue field of `w`. -/
theorem natCard_residueField_eq :
    Nat.card 𝔽_w = Nat.card (𝓞 E ⧸ w.asIdeal) :=
  Nat.card_congr (w.residueFieldEquivAdicCompletionIntegers (K := E)).symm.toEquiv

/-- **The Hecke transfer for an invariant functional.** Let `ℓ` be invariant under the group of `T`,
`f` a vacuum at the split place `w`, and `γ U` the coset representatives at `w` for the subspaces
`U` of `𝔽_wⁿ`, built from an irreducible `ϖ`. Then `(-1; q)_m ℓ(ω(g, 1) f)` is
`∑_U (-q ^ p; q)_k (q ^ p q ^ k / β) ^ dim U q ^ (dim U choose 2) ℓ(ω(g r_U, 1) f)`, where
`q` is the norm of `w`, `β` the character at `w` of the trivial pair and `r_U = (γ U)⁻¹` at `w`. -/
theorem qPochhammer_mul_apply_splitWeilRep_eq_sum
    [Fintype (Submodule 𝔽_w (n → 𝔽_w))] {p k : ℕ}
    (hn : Fintype.card n = 2 * p) (hk : Fintype.card n' = 2 * p + k) (hw : w.conjPlace ≠ w)
    (ha : (ofNormOneHom (normOneAutomorphicRestriction W.υ ^ p)).conductorExponent w = 0)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π)
    {γ : Submodule 𝔽_w (n → 𝔽_w) → GL n (w.adicCompletion E)}
    (hγ : ∀ U, ∃ A B : Matrix n n (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    {ℓ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hℓ : ∀ h f, ℓ (W.splitWeilRep s s' h₄ h₇ (1, h) f) = ℓ f)
    {f : W.spaceOfData (pairSigns s' s)} (hf : W.projOn (pairSigns s' s) {w} f = f)
    (g : adelicUnitaryGroup E s) :
    qPochhammer (-1) (q_w : ℂ) (Fintype.card n') * ℓ (W.splitWeilRep s s' h₄ h₇ (g, 1) f) =
      ∑ U : Submodule 𝔽_w (n → 𝔽_w), qPochhammer (-(q_w : ℂ) ^ p) (q_w : ℂ) k *
        ((-(-(q_w : ℂ) ^ p * (q_w : ℂ) ^ k / W.splitPlaceCharacter 1 (Fintype.card n') w π)) ^
          finrank 𝔽_w U * (q_w : ℂ) ^ (finrank 𝔽_w U).choose 2) *
        ℓ (W.splitWeilRep s s' h₄ h₇ (g * adelicUnitaryGroup.ofFinite E s
          (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw (γ U)⁻¹), 1) f) := by
  classical
  let _ : Fintype 𝔽_w := Fintype.ofFinite _
  let _ : Fintype (Submodule 𝔽_w (n' → 𝔽_w)) := Fintype.ofFinite _
  have hp : Fintype.card n / 2 = p := by omega
  have hα : (W.splitPlaceCharacter (normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2))
      (Fintype.card n) w π : ℂ) = (q_w : ℂ) ^ p := by
    rw [hp, hn]
    exact W.splitPlaceCharacter_normOneAutomorphicRestriction_pow p
      (by rw [← hπ]; exact isUniformizer_algebraMap_of_irreducible hϖ)
  obtain ⟨γ', hγ'⟩ : ∃ γ' : Submodule 𝔽_w (n' → 𝔽_w) → GL n' (w.adicCompletion E), ∀ U,
      ∃ A B : Matrix n' n' (w.adicCompletionIntegers E),
        A.map (algebraMap _ (w.adicCompletion E)) = γ' U ∧ A * B = ϖ • 1 ∧ A.residueKer = U := by
    choose γ' A B hA using fun U ↦ HeckeRing.GLn.exists_generalLinearGroup_residueKer_eq
      (K := w.adicCompletion E) hϖ.not_isUnit (by simp [hπ]) (ι := n') U
    exact ⟨γ', fun U ↦ ⟨A U, B U, hA U⟩⟩
  have h := W.sum_submodule_smul_pairWeilRep_ofSplitPlace
    (normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) 1 h₄ h₇ hw (by rw [hp]; exact ha)
    (by rw [map_one]; exact conductorExponent_one w) hϖ hπ hγ hγ' (k := k) (by omega) hf
    (-((q_w : ℂ) ^ p))
  rw [← splitWeilRep_def] at h
  have hmul (x y : adelicUnitaryGroup E s × adelicUnitaryGroup E s') (v) :
      W.splitWeilRep s s' h₄ h₇ x (W.splitWeilRep s s' h₄ h₇ y v) =
        W.splitWeilRep s s' h₄ h₇ (x * y) v := by
    rw [map_mul, mul_apply_eq_comp]
  have h' := congrArg (fun x ↦ ℓ (W.splitWeilRep s s' h₄ h₇ (g, 1) x)) h
  simp only [map_sum, map_smul, smul_eq_mul, hmul, Prod.mk_mul_mk, mul_one, one_mul] at h'
  have hinv (r : adelicUnitaryGroup E s') :
      ℓ (W.splitWeilRep s s' h₄ h₇ (g, r) f) = ℓ (W.splitWeilRep s s' h₄ h₇ (g, 1) f) := by
    have e : ((g, r) : adelicUnitaryGroup E s × adelicUnitaryGroup E s') = (1, r) * (g, 1) :=
      Prod.ext (one_mul g).symm (mul_one r).symm
    rw [e, ← hmul, hℓ]
  have h0 : (q_w : ℂ) ^ p ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  simp only [hinv, ← Finset.sum_mul, hα] at h'
  rw [neg_div, div_self h0, ← natCard_residueField_eq, sum_submodule_neg_pow_mul_pow_choose,
    finrank_fintype_fun_eq_card, natCard_residueField_eq] at h'
  rw [h', Finset.mul_sum]
  simp only [mul_assoc]

omit [DecidableEq n] [DecidableEq n'] in
/-- The weights of the Hecke transfer at `w` have total norm less than the norm of the scalar:
`∑_U |c_U| < |(-1; q)_m|`, where
`c_U = (-q ^ p; q)_k (q ^ p q ^ k / β) ^ dim U q ^ (dim U choose 2)`
for `β` the character at `w` of the trivial pair and rank `m = 2 p + k`, `k > 0`. -/
theorem sum_norm_qPochhammer_mul_lt_norm_qPochhammer [Fintype (Submodule 𝔽_w (n → 𝔽_w))]
    {p k : ℕ} (hn : Fintype.card n = 2 * p) (hp : 0 < p) (hk : Fintype.card n' = 2 * p + k)
    (hk0 : 0 < k) {π : (w.adicCompletion E)ˣ}
    (hπ : (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E)) :
    ∑ U : Submodule 𝔽_w (n → 𝔽_w), ‖qPochhammer (-(q_w : ℂ) ^ p) (q_w : ℂ) k *
      ((-(-(q_w : ℂ) ^ p * (q_w : ℂ) ^ k / W.splitPlaceCharacter 1 (Fintype.card n') w π)) ^
        finrank 𝔽_w U * (q_w : ℂ) ^ (finrank 𝔽_w U).choose 2)‖ <
      ‖qPochhammer (-1) (q_w : ℂ) (Fintype.card n')‖ := by
  let _ : Fintype 𝔽_w := Fintype.ofFinite _
  have hy : ‖-(q_w : ℂ) ^ p * (q_w : ℂ) ^ k / W.splitPlaceCharacter 1 (Fintype.card n') w π‖ ^ 2 ≤
      (Nat.card 𝔽_w : ℝ) ^ k := by
    rw [norm_div, norm_mul, norm_neg, norm_pow, norm_pow, Complex.norm_natCast,
      W.norm_splitPlaceCharacter_one _ hπ, hk, natCard_residueField_eq, div_pow, ← pow_mul,
      mul_comm _ 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : (0 : ℝ) < q_w := Nat.cast_pos.mpr Nat.card_pos
    rw [div_le_iff₀ (by positivity)]
    ring_nf
    rfl
  have h := sum_submodule_norm_qPochhammer_mul_neg_pow_mul_pow_choose_lt (K := 𝔽_w)
    (V := n → 𝔽_w) (by rw [finrank_fintype_fun_eq_card, hn]) hp hk0 hy
  rwa [natCard_residueField_eq, ← hk] at h

/-- The indicator `splitPlaceBoxIndicator w g h` is a Schwartz–Bruhat function above `w`. -/
theorem isSchwartzBruhatAbove_splitPlaceBoxIndicator (hw : w.conjPlace ≠ w)
    (g : GL n (w.adicCompletion E)) (h : GL n' (w.adicCompletion E)) :
    IsSchwartzBruhatAbove {w} (splitPlaceBoxIndicator w g h) := by
  classical
  have hB : IsSchwartzBruhatAbove {w}
      ((integralBox (K := E) (ι := n' × n) {w} : Set (n' × n → 𝔸ᶠ[E])).indicator
        fun _ ↦ (1 : ℂ)) := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using isSchwartzBruhatAbove_integralBox {w}
  convert hB.comp_smul (((adelicUnitaryGroup.finitePart E (pairSigns 1 1)
    (adelicUnitaryGroup.onHom E 1 1
      (adelicUnitaryGroup.ofFinite E 1 (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw g),
        adelicUnitaryGroup.ofFinite E 1
          (finiteAdelicUnitaryGroup.ofSplitPlace E n' w hw h))))⁻¹ :
            finiteAdelicUnitaryGroup E (n' × n)) : GL (n' × n) 𝔸ᶠ[E]) using 1
  exact funext fun x ↦ (indicator_integralBox_inv_onHom_smul (s := 1) (s' := 1) hw g h x).symm

section ZeroTerm

variable {V : FramedHermitianSpace E s} {L : Submodule E (n → E)} (hL : V.gram.IsLagrangian L)
  (T : FramedHermitianSpace E s') {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)

include hθ in
/-- **The phases of the zero terms of the translated vacua.** There is one number `v` such that
the zero term of `ω(g r_U, 1) vac` is `β ^ dim U · r · v` with `r ≥ 0`, for every subspace `U` of
`𝔽_wⁿ`, where `β` is the character at `w` of the trivial pair. -/
theorem exists_zeroTerm_splitWeilRep_ofSplitPlace_dataVacuum_eq (hw : w.conjPlace ≠ w)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π)
    {γ : Submodule 𝔽_w (n → 𝔽_w) → GL n (w.adicCompletion E)}
    (hγ : ∀ U, ∃ A B : Matrix n n (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U)
    (g : adelicUnitaryGroup E s) :
    ∃ v : ℂ, ∀ U, ∃ r : ℝ, 0 ≤ r ∧
      hL.zeroTerm T W θ (W.splitWeilRep s s' h₄ h₇ (g * adelicUnitaryGroup.ofFinite E s
        (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw (γ U)⁻¹), 1)
          (W.dataVacuum (pairSigns s' s))) =
        (W.splitPlaceCharacter 1 (Fintype.card n') w π : ℂ) ^ finrank 𝔽_w U * (r * v) := by
  classical
  obtain ⟨v, hv⟩ := hL.exists_zeroTerm_splitWeilRep_schrodingerOp_eq T W hθ h₄ h₇
    (indicatorOne_singleton_mul_star_eq_zero_iff.mpr hw) (g, 1) (W.dataVacuum (pairSigns s' s))
  refine ⟨v, fun U ↦ ?_⟩
  have hnonneg : 0 ≤ splitPlaceBoxIndicator w (γ U)⁻¹ (1 : GL n' (w.adicCompletion E)) :=
    fun x ↦ by
      rw [splitPlaceBoxIndicator_apply]
      split_ifs
      exacts [zero_le_one, le_rfl]
  obtain ⟨r, hr, h⟩ := hv _ (isSchwartzBruhatAbove_splitPlaceBoxIndicator hw (γ U)⁻¹ 1) hnonneg
  refine ⟨r, hr, ?_⟩
  have hvac := W.pairWeilRep_ofSplitPlace_inv
    (normOneAutomorphicRestriction W.υ ^ (Fintype.card n / 2)) 1 h₄ h₇ hw
    (by rw [map_one]; exact conductorExponent_one w) hϖ hπ (hγ U)
    (f := W.dataVacuum (pairSigns s' s)) W.projOn_dataVacuum
  rw [← splitWeilRep_def] at hvac
  have e : ((g * adelicUnitaryGroup.ofFinite E s (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw
      (γ U)⁻¹), 1) : adelicUnitaryGroup E s × adelicUnitaryGroup E s') = (g, 1) *
      (adelicUnitaryGroup.ofFinite E s (finiteAdelicUnitaryGroup.ofSplitPlace E n w hw (γ U)⁻¹),
        1) := by simp
  rw [e, map_mul, mul_apply_eq_comp, hvac, map_smul, map_smul, smul_eq_mul]
  exact congrArg _ h

end ZeroTerm

end TauCeti.WeilData
