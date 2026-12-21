/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.HeckeTransfer
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Bilinear Split-Place Hecke Transfer and Polynomial Extraction

This file deduces the bilinear split-place Hecke operator transfer and Hecke polynomial
extraction for the dual-pair Weil representation `(U(V_S), U(V_T))` from the operator transfer
identity `TauCeti.WeilData.pairWeilRep_splitHeckePolyEval_eq`.

## Main results

* `TauCeti.WeilData.splitHeckePolyEval_bilinear_eq`: for any `ℂ`-bilinear pairing intertwining
  `(pairWeilRepLeft, ρ_S)` and `(pairWeilRepRight, ρ_T)` at a split place `w`, and `f` fixed by
  `W.projOn (pairSigns t s) {w}`, `B f v` is spherical at `w` and satisfies the `q`-Pochhammer
  transfer identity for `splitHeckePolyEval`.
* `TauCeti.WeilData.hasSplitHeckePolynomialAt_bilinear`: if `v` has split Hecke polynomial `P_S`
  at `w`, then `B f v` has split Hecke polynomial
  `(∏ r ∈ Finset.range k, (X - C (q ^ r * α))) * P_S.scaleRoots (q ^ k * α * β⁻¹)` at `w`.
## Attribution

Adapted from `New.heckeTransfer_bilinear` in `grh/src/Lib/Weil/Unramified/HeckeTransfer.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Polynomial NumberField
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {Φ : CMType E} (W : WeilData Φ)
variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **Bilinear operator transfer.** For any `ℂ`-bilinear pairing
`B : W.spaceOfData (pairSigns t s) →ₗ[ℂ] V_S →ₗ[ℂ] Z` intertwining `(ω_L, ρ_S)` and `(ω_R, ρ_T)`
at a split place `w`, and `f` fixed by `W.projOn (pairSigns t s) {w}`, `B f v` is spherical at `w`
and satisfies `P^{ρ_T}_w(X) (B f v) = qPochhammer (α X) q k • B f (P^{ρ_S}_w(q^k α β⁻¹ X) v)`. -/
theorem splitHeckePolyEval_bilinear_eq {m n k : ℕ} (hmn : m = n + k)
    {s : Fin n → ℤˣ} {t : Fin m → ℤˣ} {a b : normOneAutomorphicCharacters E}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π)
    (ha : ∀ u : (w.adicCompletionIntegers E)ˣ,
      a.val (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w
        (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u))) = 1)
    (hb : ∀ u : (w.adicCompletionIntegers E)ˣ,
      b.val (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w
        (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u))) = 1)
    {V_S Z : Type*} [AddCommMonoid V_S] [Module ℂ V_S] [AddCommMonoid Z] [Module ℂ Z]
    {ρ_S : Representation ℂ (finiteAdelicUnitaryGroup E (Fin n)) V_S}
    {ρ_T : Representation ℂ (finiteAdelicUnitaryGroup E (Fin m)) Z}
    (B : W.spaceOfData (pairSigns t s) →ₗ[ℂ] V_S →ₗ[ℂ] Z)
    (hB_left : ∀ (g : GL (Fin n) (w.adicCompletion E)) x y,
      B (W.pairWeilRepLeft s t a b h₄ h₇ (ofSplitPlace E (Fin n) w hw g) x)
        (ρ_S (ofSplitPlace E (Fin n) w hw g) y) = B x y)
    (hB_right : ∀ (h : GL (Fin m) (w.adicCompletion E)) x y,
      B (W.pairWeilRepRight s t a b h₄ h₇ (ofSplitPlace E (Fin m) w hw h) x) y =
        ρ_T (ofSplitPlace E (Fin m) w hw h) (B x y))
    {f : W.spaceOfData (pairSigns t s)} (hf : W.projOn (pairSigns t s) {w} f = f)
    {v : V_S} (hv : v ∈ ρ_S.splitSphericalVectors w hw) (X : ℂ) :
    B f v ∈ ρ_T.splitSphericalVectors w hw ∧
      ρ_T.splitHeckePolyEval w hw X (B f v) =
        qPochhammer
            (W.frobeniusValue (normOneCharacterToCircle a) n w
              ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩ * X)
            (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) k •
          B f (ρ_S.splitHeckePolyEval w hw
            ((Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ^ k *
              W.frobeniusValue (normOneCharacterToCircle a) n w
                ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩ *
              (W.frobeniusValue (normOneCharacterToCircle b) m w
                ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩)⁻¹ *
              X) v) := by
  set α : ℂ := W.frobeniusValue (normOneCharacterToCircle a) n w
    ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩
  set β : ℂ := W.frobeniusValue (normOneCharacterToCircle b) m w
    ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩
  set q : ℂ := (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ)
  have hα : α ≠ 0 := W.frobeniusValue_ne_zero (normOneCharacterToCircle a) n w _
  obtain ⟨hf_R, hf_L⟩ := W.mem_splitSphericalVectors_of_projOn_eq h₄ h₇ hw ha hb hf
  let L : W.spaceOfData (pairSigns t s) →ₗ[ℂ] Z := (LinearMap.flip B) v
  have hL : ∀ (h : GL (Fin m) (w.adicCompletion E)) x,
      L (W.pairWeilRepRight s t a b h₄ h₇ (ofSplitPlace E (Fin m) w hw h) x) =
        ρ_T (ofSplitPlace E (Fin m) w hw h) (L x) := fun h x ↦ hB_right h x v
  refine ⟨Representation.map_mem_splitSphericalVectors hw L hL hf_R, ?_⟩
  have h1 : ρ_T.splitHeckePolyEval w hw X (B f v) =
      B ((W.pairWeilRepRight s t a b h₄ h₇).splitHeckePolyEval w hw (α * X / α) f) v := by
    rw [mul_div_cancel_left₀ X hα]
    exact (Representation.map_splitHeckePolyEval_apply hw L hL X f).symm
  rw [h1, W.pairWeilRep_splitHeckePolyEval_eq h₄ h₇ hmn hw hϖ hπ ha hb hf (α * X),
    map_smul, LinearMap.smul_apply]
  congr 1
  have hf_L' : f ∈ (W.pairWeilRepLeft s t a b h₄ h₇).splitSphericalVectors w.conjPlace
      (conjPlace_conjPlace_ne hw) := by
    rwa [Representation.splitSphericalVectors_conjPlace hw (conjPlace_conjPlace_ne hw)]
  have hv' : v ∈ ρ_S.splitSphericalVectors w.conjPlace (conjPlace_conjPlace_ne hw) := by
    rwa [Representation.splitSphericalVectors_conjPlace hw (conjPlace_conjPlace_ne hw)]
  have h_adj := Representation.splitHeckePolyEval_adjoint (conjPlace_conjPlace_ne hw) B hf_L' hv'
    (fun g x y ↦ ?_) (q ^ k * (α * X) / β)
  · have hcc : w.conjPlace.conjPlace = w := conjPlace_conjPlace w
    have h_eq : ρ_S.splitHeckePolyEval w.conjPlace.conjPlace
          (conjPlace_conjPlace_ne (conjPlace_conjPlace_ne hw)) (q ^ k * (α * X) / β) v =
        ρ_S.splitHeckePolyEval w hw (q ^ k * α * β⁻¹ * X) v := by
      have harg : q ^ k * (α * X) / β = q ^ k * α * β⁻¹ * X := by rw [div_eq_mul_inv]; ring
      rw [harg]
      have hgen : ∀ (w' : HeightOneSpectrum (𝓞 E)) (hw' : w'.conjPlace ≠ w'), w' = w →
          ρ_S.splitHeckePolyEval w' hw' (q ^ k * α * β⁻¹ * X) v =
            ρ_S.splitHeckePolyEval w hw (q ^ k * α * β⁻¹ * X) v := by
        rintro _ _ rfl; rfl
      exact hgen _ _ hcc
    rw [h_adj, h_eq]
  · -- Transport `hB_left` from `w` to `w.conjPlace`.
    have hproj : ofSplitPlace E (Fin n) w.conjPlace (conjPlace_conjPlace_ne hw) g =
        ofSplitPlace E (Fin n) w hw
          (proj E (Fin n) w
            (ofSplitPlace E (Fin n) w.conjPlace (conjPlace_conjPlace_ne hw) g)) := by
      have hsupp : ofSplitPlace E (Fin n) w.conjPlace (conjPlace_conjPlace_ne hw) g ∈
          supportedOn E (Fin n) {w, w.conjPlace} := by
        have h := ofSplitPlace_mem_supportedOn (conjPlace_conjPlace_ne hw) g
        rwa [conjPlace_conjPlace, Set.pair_comm] at h
      have hmem : ofSplitPlace E (Fin n) w.conjPlace (conjPlace_conjPlace_ne hw) g ∈
          (ofSplitPlace E (Fin n) w hw).range := by
        rwa [range_ofSplitPlace_eq_supportedOn hw]
      obtain ⟨g', hg'⟩ := hmem
      rw [← hg', proj_ofSplitPlace_self]
    rw [hproj]
    exact hB_left _ x y

/-- **Bilinear Hecke polynomial transfer.** Under the hypotheses of
`splitHeckePolyEval_bilinear_eq`, if `v` has split Hecke polynomial `P_S` at `w`, then `B f v` has
split Hecke polynomial `(∏ r ∈ Finset.range k, (X - C (q^r * α))) * P_S.scaleRoots (q^k α β⁻¹)`
at `w`. -/
theorem hasSplitHeckePolynomialAt_bilinear {m n k : ℕ} (hmn : m = n + k)
    {s : Fin n → ℤˣ} {t : Fin m → ℤˣ} {a b : normOneAutomorphicCharacters E}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π)
    (ha : ∀ u : (w.adicCompletionIntegers E)ˣ,
      a.val (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w
        (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u))) = 1)
    (hb : ∀ u : (w.adicCompletionIntegers E)ˣ,
      b.val (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w
        (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u))) = 1)
    {V_S Z : Type*} [AddCommGroup V_S] [Module ℂ V_S] [AddCommGroup Z] [Module ℂ Z]
    {ρ_S : Representation ℂ (finiteAdelicUnitaryGroup E (Fin n)) V_S}
    {ρ_T : Representation ℂ (finiteAdelicUnitaryGroup E (Fin m)) Z}
    (B : W.spaceOfData (pairSigns t s) →ₗ[ℂ] V_S →ₗ[ℂ] Z)
    (hB_left : ∀ (g : GL (Fin n) (w.adicCompletion E)) x y,
      B (W.pairWeilRepLeft s t a b h₄ h₇ (ofSplitPlace E (Fin n) w hw g) x)
        (ρ_S (ofSplitPlace E (Fin n) w hw g) y) = B x y)
    (hB_right : ∀ (h : GL (Fin m) (w.adicCompletion E)) x y,
      B (W.pairWeilRepRight s t a b h₄ h₇ (ofSplitPlace E (Fin m) w hw h) x) y =
        ρ_T (ofSplitPlace E (Fin m) w hw h) (B x y))
    {f : W.spaceOfData (pairSigns t s)} (hf : W.projOn (pairSigns t s) {w} f = f)
    {v : V_S} {P_S : ℂ[X]} (hP : ρ_S.HasSplitHeckePolynomialAt w hw v P_S) :
    ρ_T.HasSplitHeckePolynomialAt w hw (B f v)
      ((∏ r ∈ Finset.range k,
          (Polynomial.X -
            Polynomial.C ((Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ^ r *
              W.frobeniusValue (normOneCharacterToCircle a) n w
                ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩))) *
        P_S.scaleRoots ((Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ^ k *
          W.frobeniusValue (normOneCharacterToCircle a) n w
            ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩ *
          (W.frobeniusValue (normOneCharacterToCircle b) m w
            ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩)⁻¹)) := by
  set α : ℂ := W.frobeniusValue (normOneCharacterToCircle a) n w
    ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩
  set β : ℂ := W.frobeniusValue (normOneCharacterToCircle b) m w
    ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩
  set q : ℂ := (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ)
  set c : ℂ := q ^ k * α * β⁻¹
  set Q_k : ℂ[X] := ∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C (q ^ r * α))
  set Q : ℂ[X] := Q_k * P_S.scaleRoots c
  have hq : q ≠ 0 := Nat.cast_ne_zero.2 w.natCard_quotient_ne_zero
  have hsph : B f v ∈ ρ_T.splitSphericalVectors w hw :=
    (W.splitHeckePolyEval_bilinear_eq h₄ h₇ hmn hw hϖ hπ ha hb B hB_left hB_right hf
      hP.mem_splitSphericalVectors 0).1
  -- Show `Q.natDegree ≤ m`, so `Q = glnHeckePolynomial m q t'` for `t'` read off its coefficients.
  have hQk_deg : Q_k.natDegree ≤ k := by
    refine (Polynomial.natDegree_prod_le _ _).trans (le_of_eq ?_)
    calc ∑ r ∈ Finset.range k, (Polynomial.X - Polynomial.C (q ^ r * α)).natDegree
        = ∑ _ ∈ Finset.range k, 1 := Finset.sum_congr rfl fun r _ ↦ Polynomial.natDegree_X_sub_C _
      _ = k := by simp
  obtain ⟨t_S, ht_S_eq, _⟩ := hP.exists_eigenvalues
  have hPS_deg : P_S.natDegree ≤ n := by
    rw [ht_S_eq]
    exact TauCeti.natDegree_glnHeckePolynomial_le q t_S
  have hQ_deg : Q.natDegree ≤ m := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_scaleRoots]
    omega
  let t' : Fin (m + 1) → ℂ := fun j ↦
    ((-1 : ℂ) ^ (j : ℕ) * q ^ (j : ℕ).choose 2)⁻¹ * Q.coeff (m - j)
  have hQ_eq : Q = TauCeti.glnHeckePolynomial m q t' := by
    ext d
    rcases le_or_gt d m with hd | hd
    · let i : Fin (m + 1) := ⟨d, Nat.lt_succ_of_le hd⟩
      have hcoeff := TauCeti.coeff_glnHeckePolynomial_val q t' i
      rw [show d = (i : ℕ) from rfl, hcoeff]
      simp only [t', Fin.val_rev, Nat.succ_sub_succ_eq_sub, Nat.sub_sub_self i.is_le]
      have hne : (-1 : ℂ) ^ (m - (i : ℕ)) * q ^ (m - (i : ℕ)).choose 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq)
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg.trans_lt hd),
        TauCeti.coeff_glnHeckePolynomial_of_lt q t' hd]
  rw [Representation.hasSplitHeckePolynomialAt_iff]
  refine ⟨hsph, t', hQ_eq, fun j ↦ ?_⟩
  -- Handle `v = 0` separately; when `v ≠ 0`, extract `T_{w,j}(B f v) = t' j • B f v`
  -- via Vandermonde inversion.
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hinj : Function.Injective (fun z : ℂ ↦ z • v) := fun z₁ z₂ h ↦ by
      dsimp only at h
      have : (z₁ - z₂) • v = 0 := by rw [sub_smul, h, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hv0)
    obtain ⟨t₀, ht0_one, hPS_eq, _⟩ := hP.exists_eigenvalues_zero_eq_one hinj
    have hscale : P_S.scaleRoots c =
        TauCeti.glnHeckePolynomial n q (fun i ↦ c ^ (i : ℕ) * t₀ i) := by
      rw [hPS_eq, TauCeti.glnHeckePolynomial_pow_mul_eq_scaleRoots
        (by rw [ht0_one]; exact one_ne_zero)]
    -- Check that `(Q.reflect m).eval X = qPochhammer (α * X) q k * (P_S.reflect n).eval (c * X)`.
    have hQk_reflect : Q_k.reflect k =
        ∏ r ∈ Finset.range k, (1 - Polynomial.C (q ^ r * α) * Polynomial.X) := by
      have hfactor (z : ℂ) :
          (Polynomial.X - Polynomial.C z).reflect 1 = 1 - Polynomial.C z * Polynomial.X := by
        ext d
        rcases d with _ | _ | d
        · rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega : 0 ≤ 1)]
          simp [Polynomial.coeff_C, Polynomial.coeff_X]
        · rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega : 1 ≤ 1)]
          simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_one]
        · rw [Polynomial.coeff_reflect, Polynomial.revAt_eq_self_of_lt (by omega : 1 < d + 2)]
          simp [Polynomial.coeff_X, Polynomial.coeff_one]
      have hprod_deg : ∀ s' : Finset ℕ,
          (∏ r ∈ s', (Polynomial.X - Polynomial.C (q ^ r * α))).reflect s'.card =
            ∏ r ∈ s', (1 - Polynomial.C (q ^ r * α) * Polynomial.X) := by
        intro s'
        induction s' using Finset.induction_on with
        | empty => simp
        | @insert r s' hrs ih =>
          have hs'_deg : (∏ a ∈ s',
              (Polynomial.X - Polynomial.C (q ^ a * α))).natDegree ≤ s'.card := by
            refine (Polynomial.natDegree_prod_le _ _).trans (le_of_eq ?_)
            calc ∑ a ∈ s', (Polynomial.X - Polynomial.C (q ^ a * α)).natDegree
                = ∑ _ ∈ s', 1 := Finset.sum_congr rfl fun a _ ↦ Polynomial.natDegree_X_sub_C _
              _ = s'.card := by simp
          rw [Finset.prod_insert hrs, Finset.card_insert_of_notMem hrs, add_comm,
            Polynomial.reflect_mul _ _ (Polynomial.natDegree_X_sub_C _).le hs'_deg,
            hfactor (q ^ r * α), ih, Finset.prod_insert hrs]
      have h := hprod_deg (Finset.range k)
      rwa [Finset.card_range] at h
    have hQ_reflect_eval (X : ℂ) : (Q.reflect m).eval X =
        qPochhammer (α * X) q k * (P_S.reflect n).eval (c * X) := by
      have hdeg_scale : (P_S.scaleRoots c).natDegree ≤ n := by
        rw [Polynomial.natDegree_scaleRoots]
        exact hPS_deg
      rw [show m = k + n by omega, Polynomial.reflect_mul Q_k (P_S.scaleRoots c) hQk_deg hdeg_scale,
        hQk_reflect, Polynomial.eval_mul, Polynomial.eval_prod, qPochhammer_def, hscale,
        ← TauCeti.reflect_glnHeckePolynomial_comp_C_mul_X, ← hPS_eq, Polynomial.eval_comp,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      ring
    -- Therefore `∑ j, X^j • ((-1)^j q^{j(j-1)/2} (T_{w,j}(B f v) - t' j • B f v)) = 0` for all `X`.
    let wvec : Fin (m + 1) → Z := fun j ↦
      ((-1 : ℂ) ^ (j : ℕ) * q ^ (j : ℕ).choose 2) •
        (ρ_T.splitHeckeOperator w hw j (B f v) - t' j • B f v)
    have hsum_zero (X : ℂ) : ∑ j : Fin (m + 1), X ^ (j : ℕ) • wvec j = 0 := by
      have heval := (W.splitHeckePolyEval_bilinear_eq h₄ h₇ hmn hw hϖ hπ ha hb B hB_left hB_right
        hf hP.mem_splitSphericalVectors X).2
      rw [Representation.splitHeckePolyEval_apply_of_hasSplitHeckePolynomialAt hP (c * X),
        map_smul, smul_smul, ← hQ_reflect_eval X, hQ_eq, TauCeti.reflect_glnHeckePolynomial,
        ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_smul,
        Representation.splitHeckePolyEval_apply] at heval
      have hsub : (∑ j : Fin (m + 1),
          ((-X) ^ (j : ℕ) * q ^ (j : ℕ).choose 2) • ρ_T.splitHeckeOperator w hw j (B f v)) -
          ∑ j : Fin (m + 1),
            ((Polynomial.C ((-1) ^ (j : ℕ) * q ^ (j : ℕ).choose 2 * t' j) *
              Polynomial.X ^ (j : ℕ)).eval X) • B f v = 0 := sub_eq_zero.2 heval
      rw [← Finset.sum_sub_distrib] at hsub
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsub
      simp only [wvec, smul_sub, smul_smul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hpow : (-X) ^ (i : ℕ) = (-1 : ℂ) ^ (i : ℕ) * X ^ (i : ℕ) := by
        rw [neg_eq_neg_one_mul, mul_pow]
      rw [hpow]
      congr 1 <;> congr 1 <;> ring
    -- Invert the Vandermonde matrix on `0, 1, ..., m` to conclude `wvec j = 0`.
    let V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.vandermonde fun i : Fin (m + 1) ↦ (i : ℂ)
    have hV_unit : IsUnit V.det := by
      rw [isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
      intro i₁ i₂ h
      exact Fin.ext (Nat.cast_injective h)
    have hwj0 : wvec j = 0 := by
      have hsum : ∑ i : Fin (m + 1), V⁻¹ j i • ∑ l : Fin (m + 1), V i l • wvec l = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : ∑ l : Fin (m + 1), V i l • wvec l = 0 := by
          simpa [V, Matrix.vandermonde_apply] using hsum_zero (i : ℂ)
        rw [hi, smul_zero]
      have hswap : ∑ i : Fin (m + 1), V⁻¹ j i • ∑ l : Fin (m + 1), V i l • wvec l =
          ∑ l : Fin (m + 1), (∑ i : Fin (m + 1), V⁻¹ j i * V i l) • wvec l := by
        simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
      rw [hswap] at hsum
      have hmul : ∀ l : Fin (m + 1), (∑ i : Fin (m + 1), V⁻¹ j i * V i l) =
          if j = l then 1 else 0 := fun l ↦ by
        have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul V hV_unit) j) l
        simpa [Matrix.mul_apply, Matrix.one_apply] using h1
      simp only [hmul, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at hsum
      exact hsum
    have hne : (-1 : ℂ) ^ (j : ℕ) * q ^ (j : ℕ).choose 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq)
    simp only [wvec, smul_eq_zero] at hwj0
    exact sub_eq_zero.1 (hwj0.resolve_left hne)

end WeilData

end TauCeti
