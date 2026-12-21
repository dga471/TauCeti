/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel.Transfer
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.WeilAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Adjoint
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Hecke polynomial transfer for the Weil representation of a unitary dual pair

Let `E` be a CM field with CM type `Φ` and Weil data `W`, containing primitive fourth and seventh
roots of unity, let `s : Fin n → ℤˣ` and `t : Fin m → ℤˣ` be sign vectors with `m = n + k`, and
let `a, b` be automorphic characters of `U(1)` unramified at a split finite place `w` of `E`
(`w.conjPlace ≠ w`) with uniformizer `ϖ` of `𝒪_w`, image `π` in `E_wˣ`, and residue cardinality
`q = Nat.card (𝓞 E ⧸ w.asIdeal)`.

Let `ω_{a,b}` be the Weil representation of `G(s) × G(t)` on `W.spaceOfData (pairSigns t s)`
(`TauCeti.WeilData.pairWeilRep`), and write `ω_L` and `ω_R` for its restrictions to the finite
adelic unitary groups `G_f(s)` and `G_f(t)` (`TauCeti.WeilData.pairWeilRepLeft`,
`TauCeti.WeilData.pairWeilRepRight`). For any representation `ρ` of `G_f` at rank `r`, the
**evaluated split Hecke polynomial operator** at `X : A` is

`P^ρ_w(X) = ∑_{j=0}^r (-X)^j q^{j(j-1)/2} T_{w,j}` (`Representation.splitHeckePolyEval`),

so that on a vector `v` with split Hecke polynomial `P` at `w`, `P^ρ_w(X) v = (P.reflect r)(X) • v`.

Writing `α = W.frobeniusValue (normOneCharacterToCircle a) n w ϖ` and
`β = W.frobeniusValue (normOneCharacterToCircle b) m w ϖ`, we establish:

1. **Operator transfer on the Weil representation**
   (`TauCeti.WeilData.pairWeilRep_splitHeckePolyEval_eq`): if `f` is fixed by the local vacuum
   projection `P^{{w}}`, then `f` is spherical at `w` for both `ω_L` and `ω_R`, and for every
   `X : ℂ`,
   `P^{ω_R}_w(X / α) f = qPochhammer X q k • P^{ω_L}_{conj w}(q^k X / β) f`.
The bilinear pairing transfer and polynomial extraction live in
`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.HeckePolynomial`, and the
application to theta lifts lives in
`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.HeckeTransfer`.

## Main definitions

* `Representation.splitHeckePolyEval`: the evaluated reciprocal Hecke polynomial operator
  `∑ j, (-X)^j q^{j(j-1)/2} T_{w,j}`.
* `TauCeti.WeilData.normOneCharacterToCircle`: views an element of `normOneAutomorphicCharacters E`
  as a continuous `Circle`-valued character of `normOneIdeles`.
* `TauCeti.WeilData.pairWeilRepLeft`, `TauCeti.WeilData.pairWeilRepRight`: the left and right
  representations of `finiteAdelicUnitaryGroup` extracted from `W.pairWeilRep`.
* `TauCeti.adelicUnitaryGroup.rightFiniteRep`: the right-translation representation of
  `finiteAdelicUnitaryGroup E ι` on `adelicUnitaryGroup E s → ℂ`.

## Main results

* `TauCeti.WeilData.pairWeilRep_splitHeckePolyEval_eq`: the operator transfer identity on
  `W.spaceOfData (pairSigns t s)`.

## Attribution

Adapted from `New.heckeTransfer_on_space` in
`grh/src/Lib/Weil/Unramified/HeckeTransfer.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField NumberField.IsCMField Matrix Matrix.GeneralLinearGroup
open Polynomial Finset Module IsLocalRing HeckeRing.GLn TauCeti TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.finiteAdelicUnitaryGroup
open scoped NumberField NumberField.AdeleRing ComplexConjugate Kronecker WithZero

/-! ### Evaluated split Hecke polynomial operator -/

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {A V : Type*} [CommRing A] [AddCommMonoid V] [Module A V]

/-- The **evaluated split Hecke polynomial operator** of a representation `ρ` at a split place `w`
and scalar `X : A`: `∑_{j=0}^n (-X)^j q_w^{j(j-1)/2} T_{w,j}`, where
`q_w = Nat.card (𝓞 E ⧸ w.asIdeal)`. -/
def splitHeckePolyEval (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) V)
    (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) (X : A) : Module.End A V :=
  ∑ j : Fin (n + 1),
    ((-X) ^ (j : ℕ) * (Nat.card (𝓞 E ⧸ w.asIdeal) : A) ^ (j : ℕ).choose 2) •
      ρ.splitHeckeOperator w hw j

/-- Pointwise evaluation of `splitHeckePolyEval`. -/
@[simp]
theorem splitHeckePolyEval_apply (ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) V)
    (w : HeightOneSpectrum (𝓞 E)) (hw : w.conjPlace ≠ w) (X : A) (v : V) :
    ρ.splitHeckePolyEval w hw X v =
      ∑ j : Fin (n + 1),
        ((-X) ^ (j : ℕ) * (Nat.card (𝓞 E ⧸ w.asIdeal) : A) ^ (j : ℕ).choose 2) •
          ρ.splitHeckeOperator w hw j v := by
  simp [splitHeckePolyEval]

/-- On a vector with split Hecke polynomial `P` at `w`, `splitHeckePolyEval` acts by the scalar
`(P.reflect n).eval X`. -/
theorem splitHeckePolyEval_apply_of_hasSplitHeckePolynomialAt
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) V}
    {w : HeightOneSpectrum (𝓞 E)} {hw : w.conjPlace ≠ w} {v : V} {P : A[X]}
    (hP : ρ.HasSplitHeckePolynomialAt w hw v P) (X : A) :
    ρ.splitHeckePolyEval w hw X v = ((P.reflect n).eval X) • v := by
  obtain ⟨t, rfl, ht⟩ := hP.exists_eigenvalues
  rw [splitHeckePolyEval_apply, TauCeti.reflect_glnHeckePolynomial,
    ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ht j, smul_smul, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, neg_eq_neg_one_mul, mul_pow]
  congr 1
  ring

/-- A linear intertwiner at `w` commutes with `splitHeckePolyEval`. -/
theorem map_splitHeckePolyEval_apply {V' : Type*} [AddCommMonoid V'] [Module A V']
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) V}
    {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) V'}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) (L : V →ₗ[A] V')
    (hL : ∀ (x : GL (Fin n) (w.adicCompletion E)) (y : V),
      L (ρ (ofSplitPlace E (Fin n) w hw x) y) = ρ' (ofSplitPlace E (Fin n) w hw x) (L y))
    (X : A) (v : V) :
    L (ρ.splitHeckePolyEval w hw X v) = ρ'.splitHeckePolyEval w hw X (L v) := by
  simp only [splitHeckePolyEval_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_splitHeckeOperator_apply hw L hL]

/-- Adjointness of `splitHeckePolyEval` at `w` and `w.conjPlace` for an invariant bilinear
pairing on spherical vectors. -/
theorem splitHeckePolyEval_adjoint {V' Z : Type*} [AddCommMonoid V'] [Module A V']
    [AddCommMonoid Z] [Module A Z]
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) V}
    {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) V'}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (B : V →ₗ[A] V' →ₗ[A] Z) {v : V} {v' : V'}
    (hv : v ∈ ρ.splitSphericalVectors w hw) (hv' : v' ∈ ρ'.splitSphericalVectors w hw)
    (hB : ∀ (g : GL (Fin n) (w.adicCompletion E)) x y,
      B (ρ (ofSplitPlace E (Fin n) w hw g) x) (ρ' (ofSplitPlace E (Fin n) w hw g) y) = B x y)
    (X : A) :
    B (ρ.splitHeckePolyEval w hw X v) v' =
      B v (ρ'.splitHeckePolyEval w.conjPlace (conjPlace_conjPlace_ne hw) X v') := by
  have hcard : Nat.card (𝓞 E ⧸ w.conjPlace.asIdeal) = Nat.card (𝓞 E ⧸ w.asIdeal) :=
    HeightOneSpectrum.natCard_quotient_asIdeal_conjPlace w
  simp only [splitHeckePolyEval_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, hcard]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [splitHeckeOperator_adjoint hw B j hv hv' hB]

end Representation

/-! ### Left, right, and function-space representations -/

namespace TauCeti

namespace adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℤˣ)

/-- The right-translation representation of `finiteAdelicUnitaryGroup E ι` on complex functions
on `adelicUnitaryGroup E s`: `(g, y) ↦ (x ↦ y (x * ofFinite g))`. -/
def rightFiniteRep :
    Representation ℂ (finiteAdelicUnitaryGroup E ι) (adelicUnitaryGroup E s → ℂ) where
  toFun g :=
    { toFun y x := y (x * ofFinite E s g)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by ext y x; simp
  map_mul' g₁ g₂ := by ext y x; simp [mul_assoc]

/-- Pointwise evaluation of `rightFiniteRep`. -/
@[simp]
theorem rightFiniteRep_apply (g : finiteAdelicUnitaryGroup E ι)
    (y : adelicUnitaryGroup E s → ℂ) (x : adelicUnitaryGroup E s) :
    rightFiniteRep s g y x = y (x * ofFinite E s g) := by
  simp [rightFiniteRep]

end adelicUnitaryGroup

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  (s : n → ℤˣ) (t : m → ℤˣ) (a b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- View an automorphic character `a ∈ normOneAutomorphicCharacters E` as a continuous
`Circle`-valued character of `normOneIdeles (maximalRealSubfield E) E`. -/
def normOneCharacterToCircle (a : normOneAutomorphicCharacters E) :
    normOneIdeles (maximalRealSubfield E) E →ₜ* Circle where
  toFun x := ⟨(a.val x : ℂ), by simp [Submonoid.unitSphere]⟩
  map_one' := Circle.ext (by simp)
  map_mul' x y := Circle.ext (by simp only [map_mul, Units.val_mul]; exact rfl)
  continuous_toFun :=
    continuous_induced_rng.2 (Units.continuous_val.comp a.val.continuous)

/-- Pointwise coercion of `normOneCharacterToCircle`. -/
@[simp]
theorem coe_normOneCharacterToCircle_apply (a : normOneAutomorphicCharacters E)
    (x : normOneIdeles (maximalRealSubfield E) E) :
    (normOneCharacterToCircle a x : ℂ) = (a.val x : ℂ) := by
  simp only [normOneCharacterToCircle]
  rfl

/-- The left action of `finiteAdelicUnitaryGroup E n` on `W.spaceOfData (pairSigns t s)` obtained
by restricting `W.pairWeilRep s t a b h₄ h₇` to `(ofFinite g, 1)`. -/
def pairWeilRepLeft :
    Representation ℂ (finiteAdelicUnitaryGroup E n) (W.spaceOfData (pairSigns t s)) :=
  (W.pairWeilRep s t a b h₄ h₇).toRepresentation.comp
    ((adelicUnitaryGroup.ofFinite E s).prod (1 : finiteAdelicUnitaryGroup E n →*
      adelicUnitaryGroup E t))

/-- Pointwise evaluation of `pairWeilRepLeft`. -/
@[simp]
theorem pairWeilRepLeft_apply (g : finiteAdelicUnitaryGroup E n)
    (f : W.spaceOfData (pairSigns t s)) :
    W.pairWeilRepLeft s t a b h₄ h₇ g f =
      W.pairWeilRep s t a b h₄ h₇ (adelicUnitaryGroup.ofFinite E s g, 1) f := by
  simp [pairWeilRepLeft]

/-- The right action of `finiteAdelicUnitaryGroup E m` on `W.spaceOfData (pairSigns t s)` obtained
by restricting `W.pairWeilRep s t a b h₄ h₇` to `(1, ofFinite h)`. -/
def pairWeilRepRight :
    Representation ℂ (finiteAdelicUnitaryGroup E m) (W.spaceOfData (pairSigns t s)) :=
  (W.pairWeilRep s t a b h₄ h₇).toRepresentation.comp
    ((1 : finiteAdelicUnitaryGroup E m →* adelicUnitaryGroup E s).prod
      (adelicUnitaryGroup.ofFinite E t))

/-- Pointwise evaluation of `pairWeilRepRight`. -/
@[simp]
theorem pairWeilRepRight_apply (h : finiteAdelicUnitaryGroup E m)
    (f : W.spaceOfData (pairSigns t s)) :
    W.pairWeilRepRight s t a b h₄ h₇ h f =
      W.pairWeilRep s t a b h₄ h₇ (1, adelicUnitaryGroup.ofFinite E t h) f := by
  simp [pairWeilRepRight]

/-! ### Local determinant, support, and Frobenius-value identities -/

omit [IsCMField E] in
/-- The `v`-component of `det M` for `M ∈ GL_ι(𝔸ᶠ_E)` equals the determinant of the `v`-projection
of `M`. -/
theorem val_det_apply_eq_det_map_proj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : HeightOneSpectrum (𝓞 E)) (M : GL ι 𝔸ᶠ[E]) :
    ((GeneralLinearGroup.det M : 𝔸ᶠ[E]) v) =
      ((M : Matrix ι ι 𝔸ᶠ[E]).map (FiniteAdeleRing.proj E v)).det := by
  rw [GeneralLinearGroup.val_det_apply, ← FiniteAdeleRing.proj_apply]
  exact (RingHom.map_det (FiniteAdeleRing.proj E v).toRingHom (M : Matrix ι ι 𝔸ᶠ[E])).trans
    (by rw [RingHom.mapMatrix_apply]; rfl)

/-- For a split place `w` (`w.conjPlace ≠ w`), the determinant of `ofFinite (ofSplitPlace w g)` is
`ideleDivConj (ofAdicCompletion w (det g))`. -/
theorem det_ofFinite_ofSplitPlace {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ι → ℤˣ}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) (g : GL ι (w.adicCompletion E)) :
    adelicUnitaryGroup.det E u (adelicUnitaryGroup.ofFinite E u (ofSplitPlace E ι w hw g)) =
      ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w (GeneralLinearGroup.det g)) := by
  apply Subtype.ext
  rw [adelicUnitaryGroup.coe_det_ofFinite, finiteAdelicUnitaryGroup.coe_detNormOne,
    coe_ideleDivConj_ofAdicCompletion]
  congr 1
  have hsplit : (ofSplitPlace E ι w hw g : GL ι 𝔸ᶠ[E]) =
      ofAdicCompletionGL E w g * (star (ofAdicCompletionGL E w g))⁻¹ := coe_ofSplitPlace hw g
  have hdet_of : GeneralLinearGroup.det (ofAdicCompletionGL E w g) =
      FiniteAdeleRing.unitsOfAdicCompletion E w (GeneralLinearGroup.det g) := by
    refine Units.ext <| FiniteAdeleRing.ext E fun v ↦ ?_
    rw [val_det_apply_eq_det_map_proj]
    rcases eq_or_ne w v with rfl | hv
    · have hm : (ofAdicCompletionGL E w g : Matrix ι ι 𝔸ᶠ[E]).map (FiniteAdeleRing.proj E w) =
          (g : Matrix ι ι (w.adicCompletion E)) := by
        refine Matrix.ext fun i j ↦ ?_
        have h := congrArg (fun M : GL ι (w.adicCompletion E) ↦ M.val i j)
          (map_proj_ofAdicCompletionGL_self w g)
        simpa [GeneralLinearGroup.map] using h
      rw [hm]
      simp
    · have hm : (ofAdicCompletionGL E w g : Matrix ι ι 𝔸ᶠ[E]).map (FiniteAdeleRing.proj E v) =
          1 := by
        refine Matrix.ext fun i j ↦ ?_
        have h := congrArg (fun M : GL ι (v.adicCompletion E) ↦ M.val i j)
          (map_proj_ofAdicCompletionGL_of_ne hv.symm g)
        simpa [GeneralLinearGroup.map] using h
      rw [hm, Matrix.det_one]
      simp [hv.symm]
  rw [hsplit, map_mul, map_inv, div_eq_mul_inv, hdet_of]
  congr 1
  rw [← hdet_of]
  congr 1
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply]
  -- Unfold `star` on `GL` and `Units` to `star` on the underlying matrix and finite adele.
  change (star (ofAdicCompletionGL E w g : Matrix ι ι 𝔸ᶠ[E])).det =
    star (GeneralLinearGroup.det (ofAdicCompletionGL E w g) : 𝔸ᶠ[E])
  rw [GeneralLinearGroup.val_det_apply, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]

omit [IsCMField E] in
/-- For a uniformizer `ϖ` of `𝒪_w` with image `π` in `E_wˣ`, `π` is a valuation uniformizer of
`E_w`. -/
theorem isUniformizer_of_irreducible {w : HeightOneSpectrum (𝓞 E)}
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) :
    (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰).IsUniformizer (π : w.adicCompletion E) := by
  rw [TauCeti.isUniformizer_adicCompletion_iff, ← hπ]
  obtain ⟨x, hx⟩ := w.valuation_surjective E (WithZero.exp (-1 : ℤ))
  have hx_val : Valued.v (algebraMap E (w.adicCompletion E) x) = WithZero.exp (-1 : ℤ) := by
    simpa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation] using hx
  let ϖ₀ : w.adicCompletionIntegers E :=
    ⟨algebraMap E (w.adicCompletion E) x, by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, hx_val]
      exact WithZero.exp_le_exp.2 (by norm_num)⟩
  have hϖ₀_ne : ϖ₀ ≠ 0 := by
    intro h0
    have hval0 : Valued.v (ϖ₀ : w.adicCompletion E) = 0 := by rw [h0]; simp
    exact WithZero.exp_ne_zero (hx_val.symm.trans hval0)
  have hϖ₀_not_unit : ¬IsUnit ϖ₀ := by
    intro hu
    have hval1 : Valued.v (ϖ₀ : w.adicCompletion E) = 1 :=
      (Valuation.Integers.isUnit_iff_valuation_eq_one
        (Valuation.integer.integers (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰))).1 hu
    have hcontr : WithZero.exp (-1 : ℤ) = WithZero.exp (0 : ℤ) := hx_val.symm.trans hval1
    exact (by norm_num : (-1 : ℤ) ≠ 0) (WithZero.exp_injective hcontr)
  have hϖ₀_irr : Irreducible ϖ₀ := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, Ideal.ext_iff]
    intro y
    constructor
    · intro hy
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy
      have hy_lt : Valued.v (y : w.adicCompletion E) < 1 :=
        lt_of_le_of_ne y.property fun heq ↦
          hy ((Valuation.Integers.isUnit_iff_valuation_eq_one
            (Valuation.integer.integers (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰))).2 heq)
      have hy_le : Valued.v (y : w.adicCompletion E) ≤ WithZero.exp (-1 : ℤ) := by
        cases hvy : Valued.v (y : w.adicCompletion E) with
        | zero => exact bot_le
        | coe m =>
          have hm : Multiplicative.toAdd m < 0 := by
            rw [hvy] at hy_lt
            exact WithZero.coe_lt_one.1 hy_lt
          exact WithZero.coe_le_coe.2 (show Multiplicative.toAdd m ≤ -1 by omega)
      rw [Ideal.mem_span_singleton]
      have hdiv : (y : w.adicCompletion E) / (ϖ₀ : w.adicCompletion E) ∈
          w.adicCompletionIntegers E := by
        rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_div₀, hx_val]
        exact div_le_one_of_le₀ hy_le bot_le
      refine ⟨⟨(y : w.adicCompletion E) / (ϖ₀ : w.adicCompletion E), hdiv⟩, ?_⟩
      ext1
      exact (mul_div_cancel₀ _ (by
        intro h0
        exact hϖ₀_ne (Subtype.ext h0))).symm
    · intro hy
      rw [Ideal.mem_span_singleton] at hy
      obtain ⟨z, rfl⟩ := hy
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact fun hu ↦ hϖ₀_not_unit (isUnit_of_mul_isUnit_left hu)
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible (w.adicCompletionIntegers E)
    hϖ₀_irr hϖ
  have hu_val : Valued.v ((u : w.adicCompletionIntegers E) : w.adicCompletion E) = 1 :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰))).1 u.isUnit
  have hval_eq := congrArg (fun z : w.adicCompletionIntegers E ↦ Valued.v (z : w.adicCompletion E))
    hu
  have hval_eq' : Valued.v (ϖ : w.adicCompletion E) = Valued.v (ϖ₀ : w.adicCompletion E) := by
    simpa [hu_val] using hval_eq.symm
  exact hval_eq'.trans hx_val

/-- For a uniformizer `ϖ` of `𝒪_w` with image `π` in `E_wˣ`, the conjugate of
`W.adelicChar.finitePart` at the local idele `π` equals `υ_w(π)⁻¹ √q_w`. -/
theorem conj_finitePart_adelicChar_unitsOfAdicCompletion {w : HeightOneSpectrum (𝓞 E)}
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) :
    conj (W.adelicChar.finitePart (FiniteAdeleRing.unitsOfAdicCompletion E w π) : ℂ) =
      ((W.υ.finiteComponent w π : ℂˣ) : ℂ)⁻¹ * Real.sqrt (Nat.card (𝓞 E ⧸ w.asIdeal)) := by
  have hunif := isUniformizer_of_irreducible (E := E) hϖ hπ
  have hυ_eq : (W.υ.finitePart (FiniteAdeleRing.unitsOfAdicCompletion E w π) : ℂ) =
      (W.υ.finiteComponent w π : ℂ) := by
    rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.finitePart_apply,
      ← HeightOneSpectrum.ofAdicCompletion_eq_ofFiniteIdele (K := E) w π]
    rfl
  have hnorm_υ : ‖(W.υ.finiteComponent w π : ℂ)‖ = 1 := by
    rw [HeckeCharacter.finiteComponent_apply]
    exact W.isSplitting.norm_apply _
  have hconj_υ : conj (W.υ.finiteComponent w π : ℂ) =
      ((W.υ.finiteComponent w π : ℂˣ) : ℂ)⁻¹ := by
    have hmul : (W.υ.finiteComponent w π : ℂ) * conj (W.υ.finiteComponent w π : ℂ) = 1 := by
      rw [RCLike.mul_conj, hnorm_υ, RCLike.ofReal_one, one_pow]
    exact eq_inv_of_mul_eq_one_right hmul
  have hgen : (NumberField.FiniteAdeleRing.genIndex E
      (FiniteAdeleRing.unitsOfAdicCompletion E w π : 𝔸ᶠ[E]) : ℝ) =
      (Nat.card (𝓞 E ⧸ w.asIdeal) : ℝ) := by
    rw [NumberField.FiniteAdeleRing.genIndex_units_eq_inv_norm,
      FiniteAdeleRing.norm_eq_finprod_of_unit]
    have hfin : (∏ᶠ v : HeightOneSpectrum (𝓞 E),
        ‖(FiniteAdeleRing.unitsOfAdicCompletion E w π : 𝔸ᶠ[E]) v‖) =
        ‖(π : w.adicCompletion E)‖ := by
      rw [finprod_eq_single _ w]
      · simp
      · intro v hv
        simp [hv]
    have hnorm_π : ‖(π : w.adicCompletion E)‖ = (Nat.card (𝓞 E ⧸ w.asIdeal) : ℝ)⁻¹ := by
      rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow w π.ne_zero,
        TauCeti.isUniformizer_adicCompletion_iff.1 hunif, WithZero.log_exp,
        _root_.zpow_neg_one, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [hfin, hnorm_π, inv_inv]
  rw [W.finitePart_adelicChar_apply, map_mul, hυ_eq, hconj_υ, Complex.conj_ofReal, hgen,
    show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

/-- Scalar factor of the Weil action at a split place `w` for a matrix `γ` whose determinant is
associated to `ϖ^j`: when `ν` is unramified at `w`, the product
`ν(det γ / conj (det γ)) * (conj χ_𝔸(det γ))^r` equals `(W.frobeniusValue ν r w ⟨π, _⟩)^j`. -/
theorem pairWeil_scalar_of_associated_det {w : HeightOneSpectrum (𝓞 E)}
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π)
    (ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle)
    (hν : ∀ u : (w.adicCompletionIntegers E)ˣ,
      ν (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w
        (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u))) = 1)
    {r j : ℕ} {d : (w.adicCompletion E)ˣ}
    (hd : ∃ u : (w.adicCompletionIntegers E)ˣ,
      d = Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u * π ^ j) :
    (ν (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w d)) : ℂ) *
        conj (W.adelicChar.finitePart
          (FiniteAdeleRing.unitsOfAdicCompletion E w d ^ r) : ℂ) =
      (W.frobeniusValue ν r w ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩) ^ j := by
  obtain ⟨u, rfl⟩ := hd
  set u' : (w.adicCompletion E)ˣ :=
    Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u
  have hu_int : FiniteAdeleRing.unitsOfAdicCompletion E w u' ∈ integralUnits (𝓞 E) E := by
    rw [mem_integralUnits_iff]
    intro v
    rcases eq_or_ne w v with rfl | hv
    · have hu1 : Valued.v (u' : w.adicCompletion E) = 1 :=
        (Valuation.Integers.isUnit_iff_valuation_eq_one
          (Valuation.integer.integers
            (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰))).1 u.isUnit
      simpa using hu1
    · simp [hv.symm]
  have hχ_u : (W.adelicChar.finitePart (FiniteAdeleRing.unitsOfAdicCompletion E w u') : ℂ) = 1 := by
    have hker := W.integralUnits_le_ker_finitePart_adelicChar hu_int
    rw [MonoidHom.mem_ker] at hker
    simpa using congrArg (fun z : ℂˣ ↦ (z : ℂ)) hker
  have h1 : (ν (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w (u' * π ^ j))) : ℂ) =
      (ν (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w π)) : ℂ) ^ j := by
    rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, hν u, one_mul, Circle.coe_pow]
  have h_units : FiniteAdeleRing.unitsOfAdicCompletion E w (u' * π ^ j) ^ r =
      FiniteAdeleRing.unitsOfAdicCompletion E w u' ^ r *
        FiniteAdeleRing.unitsOfAdicCompletion E w π ^ (j * r) := by
    rw [map_mul, map_pow, mul_pow, ← pow_mul]
  have h2 : conj (W.adelicChar.finitePart
      (FiniteAdeleRing.unitsOfAdicCompletion E w (u' * π ^ j) ^ r) : ℂ) =
      (conj (W.adelicChar.finitePart
        (FiniteAdeleRing.unitsOfAdicCompletion E w π) : ℂ) ^ r) ^ j := by
    rw [h_units, map_mul, map_pow, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, hχ_u, one_pow, one_mul, map_pow, mul_comm j r, pow_mul]
  rw [h1, h2, W.conj_finitePart_adelicChar_unitsOfAdicCompletion hϖ hπ, frobeniusValue_def]
  ring

/-- The finite part of `onHom (1, ofFinite (ofSplitPlace w hw g))` is supported on
`{w} ∪ conjPlace ⁻¹' {w}`. -/
theorem finitePart_onHom_ofSplitPlace_right_mem_supportedOn {n m : ℕ}
    {s : Fin n → ℤˣ} {t : Fin m → ℤˣ} {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (g : GL (Fin m) (w.adicCompletion E)) :
    adelicUnitaryGroup.finitePart E (pairSigns t s)
      (adelicUnitaryGroup.onHom E s t (1, adelicUnitaryGroup.ofFinite E t
        (ofSplitPlace E (Fin m) w hw g))) ∈
      supportedOn E (Fin m × Fin n) ({w} ∪ conjPlace ⁻¹' {w}) := by
  have heq : adelicUnitaryGroup.finitePart E (pairSigns t s)
      (adelicUnitaryGroup.onHom E s t (1, adelicUnitaryGroup.ofFinite E t
        (ofSplitPlace E (Fin m) w hw g))) =
      adelicUnitaryGroup.finitePart E (pairSigns t s)
        (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s 1,
          adelicUnitaryGroup.ofFinite E t (ofSplitPlace E (Fin m) w hw g))) := by simp
  rw [heq, mem_supportedOn_iff]
  intro v hv
  have hvw : v ≠ w := fun h ↦ hv (Or.inl h)
  have hvc : v ≠ w.conjPlace := fun h ↦ hv (Or.inr (by simp [h]))
  apply Units.ext
  ext i p
  rw [finiteAdelicUnitaryGroup.proj_apply, adelicUnitaryGroup.coe_finitePart_onHom_ofFinite,
    inv_one, OneMemClass.coe_one, Units.val_one, Matrix.transpose_one, Matrix.kronecker_apply]
  have hk_v := congrArg (fun M : GL (Fin m) (v.adicCompletion E) ↦ M.val i.1 p.1)
    (proj_ofSplitPlace_of_ne hw hvw hvc g)
  rw [finiteAdelicUnitaryGroup.proj_apply] at hk_v
  rw [← FiniteAdeleRing.proj_apply, map_mul, FiniteAdeleRing.proj_apply, hk_v,
    FiniteAdeleRing.proj_apply]
  by_cases hi : i.1 = p.1 <;> by_cases hp : i.2 = p.2 <;>
    simp [hi, hp, Prod.ext_iff, Matrix.one_apply]

/-- The finite part of `onHom (ofFinite (ofSplitPlace w hw g), 1)` is supported on
`{w} ∪ conjPlace ⁻¹' {w}`. -/
theorem finitePart_onHom_ofSplitPlace_left_mem_supportedOn {n m : ℕ}
    {s : Fin n → ℤˣ} {t : Fin m → ℤˣ} {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (g : GL (Fin n) (w.adicCompletion E)) :
    adelicUnitaryGroup.finitePart E (pairSigns t s)
      (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s
        (ofSplitPlace E (Fin n) w hw g), 1)) ∈
      supportedOn E (Fin m × Fin n) ({w} ∪ conjPlace ⁻¹' {w}) := by
  have heq : adelicUnitaryGroup.finitePart E (pairSigns t s)
      (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s
        (ofSplitPlace E (Fin n) w hw g), 1)) =
      adelicUnitaryGroup.finitePart E (pairSigns t s)
        (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s
          (ofSplitPlace E (Fin n) w hw g), adelicUnitaryGroup.ofFinite E t 1)) := by simp
  rw [heq, mem_supportedOn_iff]
  intro v hv
  have hvw : v ≠ w := fun h ↦ hv (Or.inl h)
  have hvc : v ≠ w.conjPlace := fun h ↦ hv (Or.inr (by simp [h]))
  apply Units.ext
  ext r p
  rw [finiteAdelicUnitaryGroup.proj_apply, adelicUnitaryGroup.coe_finitePart_onHom_ofFinite,
    OneMemClass.coe_one, Units.val_one, Matrix.kronecker_apply, Matrix.transpose_apply]
  have hk_v := congrArg (fun M : GL (Fin n) (v.adicCompletion E) ↦ M.val p.2 r.2)
    (by rw [map_inv, proj_ofSplitPlace_of_ne hw hvw hvc g, inv_one] :
      proj E (Fin n) v (ofSplitPlace E (Fin n) w hw g)⁻¹ = 1)
  rw [finiteAdelicUnitaryGroup.proj_apply] at hk_v
  rw [← FiniteAdeleRing.proj_apply, map_mul, FiniteAdeleRing.proj_apply,
    FiniteAdeleRing.proj_apply, hk_v]
  by_cases hr : r.1 = p.1 <;> by_cases hp : r.2 = p.2 <;>
    simp [hr, hp, Prod.ext_iff, eq_comm, Matrix.one_apply]

/-- Cutting an integral finite adelic unitary matrix at `{w}` yields a matrix whose determinant
lies in `integralUnits (𝓞 E) E`. -/
theorem det_cutGL_mem_integralUnits_of_mem_integralAdelicUnitaryGroup {ι : Type*} [Fintype ι]
    [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)} {g : finiteAdelicUnitaryGroup E ι}
    (hg : g ∈ integralAdelicUnitaryGroup E ι) :
    GeneralLinearGroup.det
      ((isIdempotentElem_indicatorOne ({w} : Set (HeightOneSpectrum (𝓞 E)))).cutGL
        (g : GL ι 𝔸ᶠ[E])) ∈ integralUnits (𝓞 E) E := by
  rw [mem_integralUnits_iff]
  intro v
  rw [val_det_apply_eq_det_map_proj]
  rcases eq_or_ne w v with rfl | hv
  · have hmat : Matrix.map
        (((isIdempotentElem_indicatorOne ({w} : Set (HeightOneSpectrum (𝓞 E)))).cutGL
          (g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])) (FiniteAdeleRing.proj E w) =
        (proj E ι w g : Matrix ι ι _) := by
      ext i j
      simp [IsIdempotentElem.val_cutGL, indicatorOne_apply_of_mem (Set.mem_singleton w),
        finiteAdelicUnitaryGroup.proj_apply]
    rw [hmat]
    obtain ⟨M, hM⟩ := mem_integralAdelicUnitaryGroup_iff_forall_place.1 hg w
    rw [← hM]
    have hdet_u : ((GeneralLinearGroup.map (w.adicCompletionIntegers E).subtype M).val).det =
        (w.adicCompletionIntegers E).subtype (M.val.det) :=
      (RingHom.map_det (w.adicCompletionIntegers E).subtype M.val).symm
    rw [hdet_u]
    exact (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers
        (Valued.v : Valuation (w.adicCompletion E) ℤᵐ⁰))).1
      ((Matrix.isUnit_iff_isUnit_det M.val).1 (Units.isUnit M))
  · have hmat : Matrix.map
        (((isIdempotentElem_indicatorOne ({w} : Set (HeightOneSpectrum (𝓞 E)))).cutGL
          (g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])) (FiniteAdeleRing.proj E v) = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j <;>
        simp [IsIdempotentElem.val_cutGL, FiniteAdeleRing.proj_apply, hij, Matrix.one_apply,
          indicatorOne_apply_of_notMem (Set.notMem_singleton_iff.2 hv.symm),
          indicatorOne_apply_of_mem (Set.mem_compl_singleton_iff.2 hv.symm)]
    rw [hmat, Matrix.det_one, map_one]

/-! ### Action of `pairWeilRepLeft` and `pairWeilRepRight` on vacuum-fixed data -/

/-- A vector `f` fixed by `W.projOn (pairSigns t s) {w}` is spherical at `w` for both
`pairWeilRepLeft` and `pairWeilRepRight` when `a` and `b` are unramified at `w`. -/
theorem mem_splitSphericalVectors_of_projOn_eq {n m : ℕ} {s : Fin n → ℤˣ} {t : Fin m → ℤˣ}
    {a b : normOneAutomorphicCharacters E} {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (ha : ∀ u : (w.adicCompletionIntegers E)ˣ,
      a.val (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w
        (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u))) = 1)
    (hb : ∀ u : (w.adicCompletionIntegers E)ˣ,
      b.val (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w
        (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u))) = 1)
    {f : W.spaceOfData (pairSigns t s)} (hf : W.projOn (pairSigns t s) {w} f = f) :
    f ∈ (W.pairWeilRepRight s t a b h₄ h₇).splitSphericalVectors w hw ∧
      f ∈ (W.pairWeilRepLeft s t a b h₄ h₇).splitSphericalVectors w hw := by
  have hc : indicatorOne (K := E) ({w} : Set (HeightOneSpectrum (𝓞 E))) *
      star (indicatorOne (K := E) {w}) = 0 := by
    rw [indicatorOne_mul_star_eq_zero_iff]
    intro v hv hcv
    simp only [Set.mem_singleton_iff] at hv hcv
    exact hw (hv ▸ hcv)
  have hB : IsSchwartzBruhatAbove ({w} : Set (HeightOneSpectrum (𝓞 E)))
      ((integralBox (K := E) (ι := Fin m × Fin n) {w} :
        Set (Fin m × Fin n → 𝔸ᶠ[E])).indicator fun _ ↦ (1 : ℂ)) := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using isSchwartzBruhatAbove_integralBox {w}
  have hf_box : f = W.schrodingerOp (pairSigns t s) hc
      ⟨_, W.mem_range_schrodingerCombination hc hB⟩ f := by
    rw [W.schrodingerOp_indicator hc, hf]
  -- Helper: any integral `g_hom` supported on `{w, conj w}` fixes `f` under `dataWeilRep`.
  have hfix_data {g_hom : finiteAdelicUnitaryGroup E (Fin m × Fin n)}
      (hg_supp : g_hom ∈ supportedOn E (Fin m × Fin n) ({w} ∪ conjPlace ⁻¹' {w}))
      (hg_int : g_hom ∈ integralAdelicUnitaryGroup E (Fin m × Fin n)) :
      W.dataWeilRep (pairSigns t s) h₄ h₇ (adelicUnitaryGroup.ofFinite E (pairSigns t s) g_hom) f =
        f := by
    have hχ_one : conj (W.adelicChar.finitePart (GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne ({w} : Set (HeightOneSpectrum (𝓞 E)))).cutGL
          (g_hom : GL (Fin m × Fin n) 𝔸ᶠ[E]))) : ℂ) = 1 := by
      have hker := W.integralUnits_le_ker_finitePart_adelicChar
        (det_cutGL_mem_integralUnits_of_mem_integralAdelicUnitaryGroup (w := w) hg_int)
      rw [MonoidHom.mem_ker] at hker
      have h1 : (W.adelicChar.finitePart (GeneralLinearGroup.det
          ((isIdempotentElem_indicatorOne ({w} : Set (HeightOneSpectrum (𝓞 E)))).cutGL
            (g_hom : GL (Fin m × Fin n) 𝔸ᶠ[E]))) : ℂ) = 1 := by
        simpa using congrArg (fun z : ℂˣ ↦ (z : ℂ)) hker
      rw [h1, map_one]
    have hbox_inv : (fun x ↦ ((integralBox (K := E) (ι := Fin m × Fin n) {w} :
        Set (Fin m × Fin n → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ))) (g_hom⁻¹ • x)) =
        ((integralBox (K := E) (ι := Fin m × Fin n) {w} :
          Set (Fin m × Fin n → 𝔸ᶠ[E])).indicator fun _ ↦ (1 : ℂ)) := by
      funext x
      have hiff : g_hom⁻¹ • x ∈ integralBox (K := E) (ι := Fin m × Fin n) {w} ↔
          x ∈ integralBox (K := E) (ι := Fin m × Fin n) {w} := by
        refine ⟨fun h ↦ ?_, fun h ↦
          Matrix.mulVec_mem_integralBox (mem_integralAdelicUnitaryGroup_iff.1 (inv_mem hg_int)) h⟩
        have h' := Matrix.mulVec_mem_integralBox (mem_integralAdelicUnitaryGroup_iff.1 hg_int) h
        simpa [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec] using h'
      by_cases hx : x ∈ integralBox (K := E) (ι := Fin m × Fin n) {w}
      · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.2 hx)]
      · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.1 hx)]
    conv_lhs => rw [hf_box]
    rw [W.dataWeilRep_ofFinite_schrodingerOp h₄ h₇ hc hB hg_supp, hχ_one, one_smul]
    have hsub : (⟨fun x ↦ ((integralBox (K := E) (ι := Fin m × Fin n) {w} :
        Set (Fin m × Fin n → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ))) (g_hom⁻¹ • x),
        W.mem_range_schrodingerCombination hc (hB.comp_smul _)⟩ :
        LinearMap.range (W.schrodingerCombination (n := Fin m × Fin n) {w})) =
        ⟨_, W.mem_range_schrodingerCombination hc hB⟩ := Subtype.ext hbox_inv
    rw [hsub, ← hf_box]
  constructor
  · -- Right representation: `k ∈ GL_m(𝒪_w)` fixes `f`.
    rw [Representation.mem_splitSphericalVectors_iff_mem_weightSpace,
      Representation.mem_weightSpace]
    rintro ⟨k, hk⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, _root_.one_apply, one_smul,
      pairWeilRepRight_apply, pairWeilRep_apply, pairCharacter_apply, map_one, inv_one, mul_one]
    obtain ⟨k₀, rfl⟩ := hk
    have hdet_u : GeneralLinearGroup.det
        (GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) k₀) =
        Units.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)).toMonoidHom
          (GeneralLinearGroup.det k₀) := by
      apply Units.ext
      exact (RingHom.map_det (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))
        k₀.val).symm
    have ha_k : (a.val (adelicUnitaryGroup.det E t
        (adelicUnitaryGroup.ofFinite E t (ofSplitPlace E (Fin m) w hw
          (GeneralLinearGroup.map (algebraMap _ _) k₀)))) : ℂ) = 1 := by
      rw [det_ofFinite_ofSplitPlace, hdet_u, ha (GeneralLinearGroup.det k₀), Units.val_one]
    set g_hom := adelicUnitaryGroup.finitePart E (pairSigns t s)
      (adelicUnitaryGroup.onHom E s t (1, adelicUnitaryGroup.ofFinite E t
        (ofSplitPlace E (Fin m) w hw (GeneralLinearGroup.map (algebraMap _ _) k₀))))
    have hon : adelicUnitaryGroup.onHom E s t (1, adelicUnitaryGroup.ofFinite E t
        (ofSplitPlace E (Fin m) w hw (GeneralLinearGroup.map (algebraMap _ _) k₀))) =
        adelicUnitaryGroup.ofFinite E (pairSigns t s) g_hom := by
      have heq : g_hom = adelicUnitaryGroup.finitePart E (pairSigns t s)
          (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s 1,
            adelicUnitaryGroup.ofFinite E t (ofSplitPlace E (Fin m) w hw
              (GeneralLinearGroup.map (algebraMap _ _) k₀)))) := by simp [g_hom]
      rw [heq, ← map_one (adelicUnitaryGroup.ofFinite E s)]
      exact (adelicUnitaryGroup.ofFinite_finitePart_onHom_ofFinite 1 _).symm
    have hg_int : g_hom ∈ integralAdelicUnitaryGroup E (Fin m × Fin n) := by
      have heq : g_hom = adelicUnitaryGroup.finitePart E (pairSigns t s)
          (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s 1,
            adelicUnitaryGroup.ofFinite E t (ofSplitPlace E (Fin m) w hw
              (GeneralLinearGroup.map (algebraMap _ _) k₀)))) := by simp [g_hom]
      rw [heq]
      exact adelicUnitaryGroup.finitePart_onHom_ofFinite_mem_integralAdelicUnitaryGroup
        (one_mem _) ((ofSplitPlace_mem_integralAdelicUnitaryGroup_iff hw).2 ⟨k₀, rfl⟩)
    rw [ha_k, one_smul, hon]
    exact hfix_data (finitePart_onHom_ofSplitPlace_right_mem_supportedOn hw _) hg_int
  · -- Left representation: `k ∈ GL_n(𝒪_w)` fixes `f`.
    rw [Representation.mem_splitSphericalVectors_iff_mem_weightSpace,
      Representation.mem_weightSpace]
    rintro ⟨k, hk⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, _root_.one_apply, one_smul,
      pairWeilRepLeft_apply, pairWeilRep_apply, pairCharacter_apply, map_one, one_mul]
    obtain ⟨k₀, rfl⟩ := hk
    have hdet_u : GeneralLinearGroup.det
        (GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) k₀) =
        Units.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)).toMonoidHom
          (GeneralLinearGroup.det k₀) := by
      apply Units.ext
      exact (RingHom.map_det (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))
        k₀.val).symm
    have hb_k : (((b.val (adelicUnitaryGroup.det E s
        (adelicUnitaryGroup.ofFinite E s (ofSplitPlace E (Fin n) w hw
          (GeneralLinearGroup.map (algebraMap _ _) k₀)))))⁻¹ : ℂˣ) : ℂ) = 1 := by
      rw [det_ofFinite_ofSplitPlace, hdet_u, hb (GeneralLinearGroup.det k₀), inv_one, Units.val_one]
    set g_hom := adelicUnitaryGroup.finitePart E (pairSigns t s)
      (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s
        (ofSplitPlace E (Fin n) w hw (GeneralLinearGroup.map (algebraMap _ _) k₀)), 1))
    have hon : adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s
        (ofSplitPlace E (Fin n) w hw (GeneralLinearGroup.map (algebraMap _ _) k₀)), 1) =
        adelicUnitaryGroup.ofFinite E (pairSigns t s) g_hom := by
      have heq : g_hom = adelicUnitaryGroup.finitePart E (pairSigns t s)
          (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s
            (ofSplitPlace E (Fin n) w hw (GeneralLinearGroup.map (algebraMap _ _) k₀)),
            adelicUnitaryGroup.ofFinite E t 1)) := by simp [g_hom]
      rw [heq, ← map_one (adelicUnitaryGroup.ofFinite E t)]
      exact (adelicUnitaryGroup.ofFinite_finitePart_onHom_ofFinite _ 1).symm
    have hg_int : g_hom ∈ integralAdelicUnitaryGroup E (Fin m × Fin n) := by
      have heq : g_hom = adelicUnitaryGroup.finitePart E (pairSigns t s)
          (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s
            (ofSplitPlace E (Fin n) w hw (GeneralLinearGroup.map (algebraMap _ _) k₀)),
            adelicUnitaryGroup.ofFinite E t 1)) := by simp [g_hom]
      rw [heq]
      exact adelicUnitaryGroup.finitePart_onHom_ofFinite_mem_integralAdelicUnitaryGroup
        ((ofSplitPlace_mem_integralAdelicUnitaryGroup_iff hw).2 ⟨k₀, rfl⟩) (one_mem _)
    rw [hb_k, one_smul, hon]
    exact hfix_data (finitePart_onHom_ofSplitPlace_left_mem_supportedOn hw _) hg_int

/-- For a split place `w` and `g ∈ GL_m(E_w)`, cutting the finite part of
`onHom (1, ofSplitPlace w g)` at `{w}` has determinant `unitsOfAdicCompletion w (det g) ^ n`. -/
theorem det_cutGL_onHom_ofSplitPlace_right {m n : ℕ} {s : Fin n → ℤˣ} {t : Fin m → ℤˣ}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) (g : GL (Fin m) (w.adicCompletion E)) :
    GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne ({w} : Set (HeightOneSpectrum (𝓞 E)))).cutGL
      ((adelicUnitaryGroup.finitePart E (pairSigns t s)
        (adelicUnitaryGroup.onHom E s t (1, adelicUnitaryGroup.ofFinite E t
          (ofSplitPlace E (Fin m) w hw g))) : GL (Fin m × Fin n) 𝔸ᶠ[E]))) =
      FiniteAdeleRing.unitsOfAdicCompletion E w (GeneralLinearGroup.det g) ^ n := by
  refine Units.ext <| FiniteAdeleRing.ext E fun v ↦ ?_
  set g_hom := adelicUnitaryGroup.finitePart E (pairSigns t s)
    (adelicUnitaryGroup.onHom E s t (1, adelicUnitaryGroup.ofFinite E t
      (ofSplitPlace E (Fin m) w hw g)))
  have hg_hom_mat : ((g_hom : GL (Fin m × Fin n) 𝔸ᶠ[E]) : Matrix (Fin m × Fin n) (Fin m × Fin n)
      𝔸ᶠ[E]) = ((ofSplitPlace E (Fin m) w hw g : GL (Fin m) 𝔸ᶠ[E]) : Matrix (Fin m) (Fin m)
      𝔸ᶠ[E]) ⊗ₖ (1 : Matrix (Fin n) (Fin n) 𝔸ᶠ[E]) := by
    have h1 : (1 : adelicUnitaryGroup E s) = adelicUnitaryGroup.ofFinite E s 1 := by simp
    dsimp only [g_hom]
    rw [h1, adelicUnitaryGroup.coe_finitePart_onHom_ofFinite]
    simp
  rw [val_det_apply_eq_det_map_proj]
  rcases eq_or_ne w v with rfl | hv
  · have hmat : Matrix.map
        (((isIdempotentElem_indicatorOne ({w} : Set (HeightOneSpectrum (𝓞 E)))).cutGL
          (g_hom : GL (Fin m × Fin n) 𝔸ᶠ[E]) : Matrix (Fin m × Fin n) (Fin m × Fin n) 𝔸ᶠ[E]))
        (FiniteAdeleRing.proj E w) =
        (g : Matrix (Fin m) (Fin m) (w.adicCompletion E)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) _) := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.map_apply, IsIdempotentElem.val_cutGL, hg_hom_mat, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_sub, map_one,
        FiniteAdeleRing.proj_apply, indicatorOne_apply_of_mem (Set.mem_singleton w),
        sub_self, zero_mul, add_zero, one_mul, Matrix.kroneckerMap_apply, Matrix.one_apply]
      have hg_w := congrArg (fun Z : GL (Fin m) (w.adicCompletion E) ↦ Z.val i.1 j.1)
        (proj_ofSplitPlace_self hw g)
      rw [finiteAdelicUnitaryGroup.proj_apply] at hg_w
      rw [hg_w]
      by_cases hj : i.2 = j.2 <;> simp [hj]
    rw [hmat, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one, Fintype.card_fin,
      Units.val_pow_eq_pow_val, ← FiniteAdeleRing.proj_apply, map_pow,
      FiniteAdeleRing.proj_apply, FiniteAdeleRing.coe_unitsOfAdicCompletion_apply]
    simp
  · have hmat : Matrix.map
        (((isIdempotentElem_indicatorOne ({w} : Set (HeightOneSpectrum (𝓞 E)))).cutGL
          (g_hom : GL (Fin m × Fin n) 𝔸ᶠ[E]) : Matrix (Fin m × Fin n) (Fin m × Fin n) 𝔸ᶠ[E]))
        (FiniteAdeleRing.proj E v) = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j <;>
        simp [IsIdempotentElem.val_cutGL, FiniteAdeleRing.proj_apply, hij, Matrix.one_apply,
          indicatorOne_apply_of_notMem (Set.notMem_singleton_iff.2 hv.symm),
          indicatorOne_apply_of_mem (Set.mem_compl_singleton_iff.2 hv.symm)]
    rw [hmat, Matrix.det_one, Units.val_pow_eq_pow_val, ← FiniteAdeleRing.proj_apply, map_pow,
      FiniteAdeleRing.proj_apply, FiniteAdeleRing.coe_unitsOfAdicCompletion_apply]
    simp [hv.symm]

/-- For a split place `w` and `g ∈ GL_n(E_w)`, cutting the finite part of
`onHom (ofSplitPlace w g, 1)` at `{w}` has determinant `unitsOfAdicCompletion w (det g⁻¹) ^ m`. -/
theorem det_cutGL_onHom_ofSplitPlace_left {m n : ℕ} {s : Fin n → ℤˣ} {t : Fin m → ℤˣ}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w) (g : GL (Fin n) (w.adicCompletion E)) :
    GeneralLinearGroup.det
        ((isIdempotentElem_indicatorOne ({w} : Set (HeightOneSpectrum (𝓞 E)))).cutGL
      ((adelicUnitaryGroup.finitePart E (pairSigns t s)
        (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s
          (ofSplitPlace E (Fin n) w hw g), 1)) : GL (Fin m × Fin n) 𝔸ᶠ[E]))) =
      FiniteAdeleRing.unitsOfAdicCompletion E w (GeneralLinearGroup.det g⁻¹) ^ m := by
  refine Units.ext <| FiniteAdeleRing.ext E fun v ↦ ?_
  set g_hom := adelicUnitaryGroup.finitePart E (pairSigns t s)
    (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s
      (ofSplitPlace E (Fin n) w hw g), 1))
  have hg_hom_mat : ((g_hom : GL (Fin m × Fin n) 𝔸ᶠ[E]) : Matrix (Fin m × Fin n) (Fin m × Fin n)
      𝔸ᶠ[E]) = (1 : Matrix (Fin m) (Fin m) 𝔸ᶠ[E]) ⊗ₖ
      (((ofSplitPlace E (Fin n) w hw g)⁻¹ : GL (Fin n) 𝔸ᶠ[E]) : Matrix (Fin n) (Fin n) 𝔸ᶠ[E])ᵀ := by
    have h1 : (1 : adelicUnitaryGroup E t) = adelicUnitaryGroup.ofFinite E t 1 := by simp
    dsimp only [g_hom]
    rw [h1, adelicUnitaryGroup.coe_finitePart_onHom_ofFinite]
    simp
  rw [val_det_apply_eq_det_map_proj]
  rcases eq_or_ne w v with rfl | hv
  · have hmat : Matrix.map
        (((isIdempotentElem_indicatorOne ({w} : Set (HeightOneSpectrum (𝓞 E)))).cutGL
          (g_hom : GL (Fin m × Fin n) 𝔸ᶠ[E]) : Matrix (Fin m × Fin n) (Fin m × Fin n) 𝔸ᶠ[E]))
        (FiniteAdeleRing.proj E w) =
        (1 : Matrix (Fin m) (Fin m) _) ⊗ₖ
          ((g⁻¹ : GL (Fin n) (w.adicCompletion E)) : Matrix (Fin n) (Fin n) _)ᵀ := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.map_apply, IsIdempotentElem.val_cutGL, hg_hom_mat, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_sub, map_one,
        FiniteAdeleRing.proj_apply, indicatorOne_apply_of_mem (Set.mem_singleton w),
        sub_self, zero_mul, add_zero, one_mul, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
        Matrix.one_apply]
      have hg_w := congrArg (fun Z : GL (Fin n) (w.adicCompletion E) ↦ Z.val j.2 i.2)
        (by rw [map_inv, proj_ofSplitPlace_self hw g] :
          proj E (Fin n) w (ofSplitPlace E (Fin n) w hw g)⁻¹ = g⁻¹)
      rw [finiteAdelicUnitaryGroup.proj_apply] at hg_w
      rw [← InvMemClass.coe_inv, hg_w]
      by_cases hi : i.1 = j.1 <;> simp [hi]
    rw [hmat, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Matrix.det_transpose,
      Fintype.card_fin, Units.val_pow_eq_pow_val, ← FiniteAdeleRing.proj_apply, map_pow,
      FiniteAdeleRing.proj_apply, FiniteAdeleRing.coe_unitsOfAdicCompletion_apply]
    simp
  · have hmat : Matrix.map
        (((isIdempotentElem_indicatorOne ({w} : Set (HeightOneSpectrum (𝓞 E)))).cutGL
          (g_hom : GL (Fin m × Fin n) 𝔸ᶠ[E]) : Matrix (Fin m × Fin n) (Fin m × Fin n) 𝔸ᶠ[E]))
        (FiniteAdeleRing.proj E v) = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j <;>
        simp [IsIdempotentElem.val_cutGL, FiniteAdeleRing.proj_apply, hij, Matrix.one_apply,
          indicatorOne_apply_of_notMem (Set.notMem_singleton_iff.2 hv.symm),
          indicatorOne_apply_of_mem (Set.mem_compl_singleton_iff.2 hv.symm)]
    rw [hmat, Matrix.det_one, Units.val_pow_eq_pow_val, ← FiniteAdeleRing.proj_apply, map_pow,
      FiniteAdeleRing.proj_apply, FiniteAdeleRing.coe_unitsOfAdicCompletion_apply]
    simp [hv.symm]

/-- Translating the `{w}`-integral box indicator by the inverse of `onHom (1, ofSplitPlace w g)`
evaluates to the local integral-matrix indicator at `g⁻¹ * M`. -/
theorem indicator_integralBox_onHom_ofSplitPlace_right {m n : ℕ} {s : Fin n → ℤˣ}
    {t : Fin m → ℤˣ} {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (g : GL (Fin m) (w.adicCompletion E)) (x : Fin m × Fin n → 𝔸ᶠ[E]) :
    (integralBox (K := E) (ι := Fin m × Fin n) {w} : Set (Fin m × Fin n → 𝔸ᶠ[E])).indicator
        (fun _ ↦ (1 : ℂ))
        ((adelicUnitaryGroup.finitePart E (pairSigns t s)
          (adelicUnitaryGroup.onHom E s t (1, adelicUnitaryGroup.ofFinite E t
            (ofSplitPlace E (Fin m) w hw g))))⁻¹ • x) =
      ({N : Matrix (Fin m) (Fin n) (w.adicCompletion E) |
          ∀ a b, N a b ∈
            (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)).range}).indicator
        (fun _ ↦ (1 : ℂ))
        (((g⁻¹ : GL (Fin m) (w.adicCompletion E)) : Matrix (Fin m) (Fin m) _) *
          Matrix.of fun r c ↦ x (r, c) w) := by
  set M : Matrix (Fin m) (Fin n) (w.adicCompletion E) := Matrix.of fun r c ↦ x (r, c) w
  set intMat : Set (Matrix (Fin m) (Fin n) (w.adicCompletion E)) :=
    {N | ∀ a b, N a b ∈ (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)).range}
  set k_hom := (adelicUnitaryGroup.finitePart E (pairSigns t s)
    (adelicUnitaryGroup.onHom E s t (1, adelicUnitaryGroup.ofFinite E t
      (ofSplitPlace E (Fin m) w hw g))))⁻¹
  have hcoord (r : Fin m) (c : Fin n) :
      (k_hom • x) (r, c) w = (((g⁻¹).val : Matrix (Fin m) (Fin m) _) * M) r c := by
    let Xmat : Matrix (Fin m) (Fin n) 𝔸ᶠ[E] := Matrix.of fun i j ↦ x (i, j)
    have hmul := adelicUnitaryGroup.mul_mul_inv_apply_eq_sum_onHom_snd (s := s) (s' := t)
      ((1 : adelicUnitaryGroup E s),
        adelicUnitaryGroup.ofFinite E t (ofSplitPlace E (Fin m) w hw g⁻¹)) Xmat r c
    have hkx : (k_hom • x) (r, c) =
        (((ofSplitPlace E (Fin m) w hw g⁻¹ : GL (Fin m) 𝔸ᶠ[E]) : Matrix (Fin m) (Fin m) 𝔸ᶠ[E]) *
          Xmat) r c := by
      have hk_eq : k_hom = adelicUnitaryGroup.finitePart E (pairSigns t s)
          (adelicUnitaryGroup.onHom E s t
            (1, adelicUnitaryGroup.ofFinite E t (ofSplitPlace E (Fin m) w hw g⁻¹))) := by
        simp [k_hom, ← map_inv]
      rw [hk_eq, Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec,
        dotProduct]
      simpa [Xmat, adelicUnitaryGroup.coe_finitePart] using hmul.symm
    rw [hkx, Matrix.mul_apply, ← FiniteAdeleRing.proj_apply, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hgw := congrArg (fun Z : GL (Fin m) (w.adicCompletion E) ↦ Z.val r p)
      (proj_ofSplitPlace_self hw g⁻¹)
    rw [finiteAdelicUnitaryGroup.proj_apply] at hgw
    rw [map_mul, FiniteAdeleRing.proj_apply, hgw, FiniteAdeleRing.proj_apply]
    rfl
  have hmem_iff : k_hom • x ∈ integralBox (K := E) (ι := Fin m × Fin n) {w} ↔
      (((g⁻¹).val : Matrix (Fin m) (Fin m) _) * M) ∈ intMat := by
    rw [mem_integralBox_iff_forall_mem]
    constructor
    · intro h r c
      have hrc := h (r, c) w (Set.mem_singleton w)
      rw [hcoord r c] at hrc
      exact ⟨⟨_, hrc⟩, rfl⟩
    · rintro h ⟨r, c⟩ v hv
      rw [Set.mem_singleton_iff.1 hv, hcoord r c]
      obtain ⟨y, hy⟩ := h r c
      exact hy ▸ y.property
  classical
  rw [Set.indicator_apply, Set.indicator_apply]
  exact if_congr (by simpa only [SetLike.mem_coe] using hmem_iff) rfl rfl

/-- Translating the `{w}`-integral box indicator by the inverse of `onHom (ofSplitPlace w g⁻¹, 1)`
evaluates to the local integral-matrix indicator at `M * g⁻¹`. -/
theorem indicator_integralBox_onHom_ofSplitPlace_left {m n : ℕ} {s : Fin n → ℤˣ}
    {t : Fin m → ℤˣ} {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    (g : GL (Fin n) (w.adicCompletion E)) (x : Fin m × Fin n → 𝔸ᶠ[E]) :
    (integralBox (K := E) (ι := Fin m × Fin n) {w} : Set (Fin m × Fin n → 𝔸ᶠ[E])).indicator
        (fun _ ↦ (1 : ℂ))
        ((adelicUnitaryGroup.finitePart E (pairSigns t s)
          (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s
            (ofSplitPlace E (Fin n) w hw g⁻¹), 1)))⁻¹ • x) =
      ({N : Matrix (Fin m) (Fin n) (w.adicCompletion E) |
          ∀ a b, N a b ∈
            (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)).range}).indicator
        (fun _ ↦ (1 : ℂ))
        ((Matrix.of fun r c ↦ x (r, c) w) *
          ((g⁻¹ : GL (Fin n) (w.adicCompletion E)) : Matrix (Fin n) (Fin n) _)) := by
  set M : Matrix (Fin m) (Fin n) (w.adicCompletion E) := Matrix.of fun r c ↦ x (r, c) w
  set intMat : Set (Matrix (Fin m) (Fin n) (w.adicCompletion E)) :=
    {N | ∀ a b, N a b ∈ (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)).range}
  set k_hom := (adelicUnitaryGroup.finitePart E (pairSigns t s)
    (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s
      (ofSplitPlace E (Fin n) w hw g⁻¹), 1)))⁻¹
  have hcoord (r : Fin m) (c : Fin n) :
      (k_hom • x) (r, c) w = (M * ((g⁻¹).val : Matrix (Fin n) (Fin n) _)) r c := by
    let Xmat : Matrix (Fin m) (Fin n) 𝔸ᶠ[E] := Matrix.of fun i j ↦ x (i, j)
    have hmul := adelicUnitaryGroup.mul_mul_inv_apply_eq_sum_onHom_snd (s := s) (s' := t)
      (adelicUnitaryGroup.ofFinite E s (ofSplitPlace E (Fin n) w hw g),
        (1 : adelicUnitaryGroup E t)) Xmat r c
    have hkx : (k_hom • x) (r, c) =
        (Xmat * (((ofSplitPlace E (Fin n) w hw g)⁻¹ : GL (Fin n) 𝔸ᶠ[E]) :
          Matrix (Fin n) (Fin n) 𝔸ᶠ[E])) r c := by
      have hk_eq : k_hom = adelicUnitaryGroup.finitePart E (pairSigns t s)
          (adelicUnitaryGroup.onHom E s t
            (adelicUnitaryGroup.ofFinite E s (ofSplitPlace E (Fin n) w hw g), 1)) := by
        simp [k_hom, ← map_inv]
      rw [hk_eq, Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec,
        dotProduct]
      simpa [Xmat, adelicUnitaryGroup.coe_finitePart] using hmul.symm
    rw [hkx, Matrix.mul_apply, ← FiniteAdeleRing.proj_apply, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hgw := congrArg (fun Z : GL (Fin n) (w.adicCompletion E) ↦ Z.val p c)
      (by rw [map_inv, proj_ofSplitPlace_self hw g] :
        proj E (Fin n) w (ofSplitPlace E (Fin n) w hw g)⁻¹ = g⁻¹)
    rw [finiteAdelicUnitaryGroup.proj_apply] at hgw
    rw [map_mul, FiniteAdeleRing.proj_apply, FiniteAdeleRing.proj_apply, ← InvMemClass.coe_inv, hgw]
    rfl
  have hmem_iff : k_hom • x ∈ integralBox (K := E) (ι := Fin m × Fin n) {w} ↔
      (M * ((g⁻¹).val : Matrix (Fin n) (Fin n) _)) ∈ intMat := by
    rw [mem_integralBox_iff_forall_mem]
    constructor
    · intro h r c
      have hrc := h (r, c) w (Set.mem_singleton w)
      rw [hcoord r c] at hrc
      exact ⟨⟨_, hrc⟩, rfl⟩
    · rintro h ⟨r, c⟩ v hv
      rw [Set.mem_singleton_iff.1 hv, hcoord r c]
      obtain ⟨y, hy⟩ := h r c
      exact hy ▸ y.property
  classical
  rw [Set.indicator_apply, Set.indicator_apply]
  exact if_congr (by simpa only [SetLike.mem_coe] using hmem_iff) rfl rfl

/-- Action of `pairWeilRepRight` at `ofSplitPlace w g` on a `{w}`-vacuum vector `f` when `det g` is
associated to `π^j` over `𝒪_w`. -/
theorem pairWeilRepRight_ofSplitPlace_eq_schrodingerOp {m n : ℕ}
    {s : Fin n → ℤˣ} {t : Fin m → ℤˣ} {a b : normOneAutomorphicCharacters E}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π)
    (ha : ∀ u : (w.adicCompletionIntegers E)ˣ,
      a.val (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w
        (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u))) = 1)
    {hc : indicatorOne (K := E) ({w} : Set (HeightOneSpectrum (𝓞 E))) *
        star (indicatorOne (K := E) {w}) = 0}
    {hB : IsSchwartzBruhatAbove ({w} : Set (HeightOneSpectrum (𝓞 E)))
        ((integralBox (K := E) (ι := Fin m × Fin n) {w} :
          Set (Fin m × Fin n → 𝔸ᶠ[E])).indicator fun _ ↦ (1 : ℂ))}
    {f : W.spaceOfData (pairSigns t s)} (hf : W.projOn (pairSigns t s) {w} f = f)
    (g : GL (Fin m) (w.adicCompletion E)) {j : ℕ}
    (hd : ∃ u₀ : (w.adicCompletionIntegers E)ˣ,
      GeneralLinearGroup.det g =
        Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u₀ * π ^ j) :
    W.pairWeilRepRight s t a b h₄ h₇ (ofSplitPlace E (Fin m) w hw g) f =
      W.frobeniusValue (normOneCharacterToCircle a) n w
          ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩ ^ j •
        W.schrodingerOp (pairSigns t s) hc
          ⟨fun x ↦ (integralBox (K := E) (ι := Fin m × Fin n) {w} :
              Set (Fin m × Fin n → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ))
              ((adelicUnitaryGroup.finitePart E (pairSigns t s)
                (adelicUnitaryGroup.onHom E s t (1, adelicUnitaryGroup.ofFinite E t
                  (ofSplitPlace E (Fin m) w hw g))))⁻¹ • x),
            W.mem_range_schrodingerCombination hc (hB.comp_smul _)⟩ f := by
  have hf_box : f = W.schrodingerOp (pairSigns t s) hc
      ⟨_, W.mem_range_schrodingerCombination hc hB⟩ f := by
    rw [W.schrodingerOp_indicator hc, hf]
  set g_hom := adelicUnitaryGroup.finitePart E (pairSigns t s)
    (adelicUnitaryGroup.onHom E s t (1, adelicUnitaryGroup.ofFinite E t
      (ofSplitPlace E (Fin m) w hw g)))
  have hon : adelicUnitaryGroup.onHom E s t (1, adelicUnitaryGroup.ofFinite E t
      (ofSplitPlace E (Fin m) w hw g)) =
      adelicUnitaryGroup.ofFinite E (pairSigns t s) g_hom := by
    have heq : g_hom = adelicUnitaryGroup.finitePart E (pairSigns t s)
        (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s 1,
          adelicUnitaryGroup.ofFinite E t (ofSplitPlace E (Fin m) w hw g))) := by simp [g_hom]
    rw [heq, ← map_one (adelicUnitaryGroup.ofFinite E s)]
    exact (adelicUnitaryGroup.ofFinite_finitePart_onHom_ofFinite 1 _).symm
  rw [pairWeilRepRight_apply, pairWeilRep_apply, pairCharacter_apply]
  dsimp only
  rw [map_one, map_one, inv_one, mul_one, hon]
  conv_lhs => rw [hf_box]
  rw [W.dataWeilRep_ofFinite_schrodingerOp h₄ h₇ hc hB
      (finitePart_onHom_ofSplitPlace_right_mem_supportedOn hw g),
    smul_smul, det_ofFinite_ofSplitPlace, det_cutGL_onHom_ofSplitPlace_right]
  have hsc := W.pairWeil_scalar_of_associated_det (r := n) hϖ hπ (normOneCharacterToCircle a)
    (fun u ↦ Circle.ext (by rw [coe_normOneCharacterToCircle_apply, ha u]; rfl)) hd
  simpa [coe_normOneCharacterToCircle_apply] using congrArg (· • _) hsc

/-- Action of `pairWeilRepLeft` at `ofSplitPlace w g⁻¹` on a `{w}`-vacuum vector `f` when `det g`
is associated to `π^i` over `𝒪_w`. -/
theorem pairWeilRepLeft_ofSplitPlace_eq_schrodingerOp {m n : ℕ}
    {s : Fin n → ℤˣ} {t : Fin m → ℤˣ} {a b : normOneAutomorphicCharacters E}
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π)
    (hb : ∀ u : (w.adicCompletionIntegers E)ˣ,
      b.val (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w
        (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u))) = 1)
    {hc : indicatorOne (K := E) ({w} : Set (HeightOneSpectrum (𝓞 E))) *
        star (indicatorOne (K := E) {w}) = 0}
    {hB : IsSchwartzBruhatAbove ({w} : Set (HeightOneSpectrum (𝓞 E)))
        ((integralBox (K := E) (ι := Fin m × Fin n) {w} :
          Set (Fin m × Fin n → 𝔸ᶠ[E])).indicator fun _ ↦ (1 : ℂ))}
    {f : W.spaceOfData (pairSigns t s)} (hf : W.projOn (pairSigns t s) {w} f = f)
    (g : GL (Fin n) (w.adicCompletion E)) {i : ℕ}
    (hd : ∃ u₀ : (w.adicCompletionIntegers E)ˣ,
      GeneralLinearGroup.det g =
        Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u₀ * π ^ i) :
    W.pairWeilRepLeft s t a b h₄ h₇ (ofSplitPlace E (Fin n) w hw g⁻¹) f =
      W.frobeniusValue (normOneCharacterToCircle b) m w
          ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩ ^ i •
        W.schrodingerOp (pairSigns t s) hc
          ⟨fun x ↦ (integralBox (K := E) (ι := Fin m × Fin n) {w} :
              Set (Fin m × Fin n → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ))
              ((adelicUnitaryGroup.finitePart E (pairSigns t s)
                (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s
                  (ofSplitPlace E (Fin n) w hw g⁻¹), 1)))⁻¹ • x),
            W.mem_range_schrodingerCombination hc (hB.comp_smul _)⟩ f := by
  have hf_box : f = W.schrodingerOp (pairSigns t s) hc
      ⟨_, W.mem_range_schrodingerCombination hc hB⟩ f := by
    rw [W.schrodingerOp_indicator hc, hf]
  set g_hom := adelicUnitaryGroup.finitePart E (pairSigns t s)
    (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s
      (ofSplitPlace E (Fin n) w hw g⁻¹), 1))
  have hon : adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s
      (ofSplitPlace E (Fin n) w hw g⁻¹), 1) =
      adelicUnitaryGroup.ofFinite E (pairSigns t s) g_hom := by
    have heq : g_hom = adelicUnitaryGroup.finitePart E (pairSigns t s)
        (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s
          (ofSplitPlace E (Fin n) w hw g⁻¹), adelicUnitaryGroup.ofFinite E t 1)) := by simp [g_hom]
    rw [heq, ← map_one (adelicUnitaryGroup.ofFinite E t)]
    exact (adelicUnitaryGroup.ofFinite_finitePart_onHom_ofFinite _ 1).symm
  rw [pairWeilRepLeft_apply, pairWeilRep_apply, pairCharacter_apply]
  dsimp only
  rw [map_one, map_one, one_mul, hon]
  conv_lhs => rw [hf_box]
  rw [W.dataWeilRep_ofFinite_schrodingerOp h₄ h₇ hc hB
      (finitePart_onHom_ofSplitPlace_left_mem_supportedOn hw g⁻¹),
    smul_smul, det_ofFinite_ofSplitPlace, det_cutGL_onHom_ofSplitPlace_left]
  have hsc := W.pairWeil_scalar_of_associated_det (r := m) hϖ hπ (normOneCharacterToCircle b)
    (fun u ↦ Circle.ext (by rw [coe_normOneCharacterToCircle_apply, hb u]; rfl)) hd
  congr 1
  simpa [map_inv, coe_normOneCharacterToCircle_apply] using hsc

/-- **Operator transfer on the pair Weil representation.** Let `m = n + k`, `w` a split finite
place of `E` with uniformizer `ϖ` and image `π` in `E_wˣ`, and `a, b` automorphic characters of
`U(1)` unramified at `w`. For every `f` fixed by `W.projOn (pairSigns t s) {w}` and every `X : ℂ`,
`P^{ω_R}_w(X / α) f = qPochhammer X q k • P^{ω_L}_{conj w}(q^k X / β) f`,
where `α = W.frobeniusValue (normOneCharacterToCircle a) n w ⟨π, _⟩`,
`β = W.frobeniusValue (normOneCharacterToCircle b) m w ⟨π, _⟩`, and
`q = Nat.card (𝓞 E ⧸ w.asIdeal)`. -/
theorem pairWeilRep_splitHeckePolyEval_eq {m n k : ℕ} (hmn : m = n + k)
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
    {f : W.spaceOfData (pairSigns t s)} (hf : W.projOn (pairSigns t s) {w} f = f) (X : ℂ) :
    (W.pairWeilRepRight s t a b h₄ h₇).splitHeckePolyEval w hw
        (X / W.frobeniusValue (normOneCharacterToCircle a) n w
          ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩) f =
      qPochhammer X (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) k •
        (W.pairWeilRepLeft s t a b h₄ h₇).splitHeckePolyEval w.conjPlace
          (conjPlace_conjPlace_ne hw)
          ((Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ^ k * X /
            W.frobeniusValue (normOneCharacterToCircle b) m w
              ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩) f := by
  classical
  -- Phase 1: set up the local uniformizer, Frobenius values, and residue-kernel representatives.
  set q : ℂ := (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ)
  set α : ℂ := W.frobeniusValue (normOneCharacterToCircle a) n w
    ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩
  set β : ℂ := W.frobeniusValue (normOneCharacterToCircle b) m w
    ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩
  have hα : α ≠ 0 := W.frobeniusValue_ne_zero (normOneCharacterToCircle a) n w _
  have hβ : β ≠ 0 := W.frobeniusValue_ne_zero (normOneCharacterToCircle b) m w _
  have hc : indicatorOne (K := E) ({w} : Set (HeightOneSpectrum (𝓞 E))) *
      star (indicatorOne (K := E) {w}) = 0 := by
    rw [indicatorOne_mul_star_eq_zero_iff]
    intro v hv hcv
    simp only [Set.mem_singleton_iff] at hv hcv
    exact hw (hv ▸ hcv)
  have hB : IsSchwartzBruhatAbove ({w} : Set (HeightOneSpectrum (𝓞 E)))
      ((integralBox (K := E) (ι := Fin m × Fin n) {w} :
        Set (Fin m × Fin n → 𝔸ᶠ[E])).indicator fun _ ↦ (1 : ℂ)) := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using isSchwartzBruhatAbove_integralBox {w}
  obtain ⟨hf_R, hf_L⟩ := W.mem_splitSphericalVectors_of_projOn_eq h₄ h₇ hw ha hb hf
  have hres_card : Nat.card (ResidueField (w.adicCompletionIntegers E)) =
      Nat.card (𝓞 E ⧸ w.asIdeal) :=
    Nat.card_congr (w.residueFieldEquivAdicCompletionIntegers (K := E)).symm.toEquiv
  have : Finite (ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (hres_card ▸ w.natCard_quotient_ne_zero)
  have : Fintype (ResidueField (w.adicCompletionIntegers E)) := Fintype.ofFinite _
  let s_m (j : Fin (m + 1)) : Finset (Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin m → ResidueField (w.adicCompletionIntegers E))) :=
    Finset.univ.filter fun U ↦ finrank (ResidueField (w.adicCompletionIntegers E)) U = j
  let s_n (i : Fin (n + 1)) : Finset (Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E))) :=
    Finset.univ.filter fun V ↦ finrank (ResidueField (w.adicCompletionIntegers E)) V = i
  have hchoose (r : ℕ) (U : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin r → ResidueField (w.adicCompletionIntegers E))) :
      ∃ γ : GL (Fin r) (w.adicCompletion E),
        ∃ C D : Matrix (Fin r) (Fin r) (w.adicCompletionIntegers E),
          C.map (algebraMap _ (w.adicCompletion E)) = γ ∧ C * D = ϖ • 1 ∧ C.residueKer = U := by
    obtain ⟨C, D, hCD, hker⟩ :=
      exists_mul_eq_smul_one_and_residueKer_eq (R := w.adicCompletionIntegers E) hϖ U
    have hdet : Associated C.det (ϖ ^ finrank (ResidueField (w.adicCompletionIntegers E)) U) := by
      rw [← hker]
      exact associated_det_pow_finrank_residueKer hϖ hCD
    have hC_unit : IsUnit (C.map (algebraMap _ (w.adicCompletion E))).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero, ne_eq,
        map_eq_zero_iff _ (IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ)]
      exact fun h0 ↦ pow_ne_zero _ hϖ.ne_zero (hdet.eq_zero_iff.1 h0)
    exact ⟨((Matrix.isUnit_iff_isUnit_det _).2 hC_unit).unit, C, D, rfl, hCD, hker⟩
  let γ_m U := (hchoose m U).choose
  have hγ_m U := (hchoose m U).choose_spec
  let γ_n V := (hchoose n V).choose
  have hγ_n V := (hchoose n V).choose_spec
  let boxM : (Fin m × Fin n → 𝔸ᶠ[E]) → ℂ :=
    (integralBox (K := E) (ι := Fin m × Fin n) {w} : Set (Fin m × Fin n → 𝔸ᶠ[E])).indicator
      fun _ ↦ 1
  -- Phase 2: assemble both sides inside `W.schrodingerOp` using the single-coset action lemmas.
  have hLHS : (W.pairWeilRepRight s t a b h₄ h₇).splitHeckePolyEval w hw (X / α) f =
      W.schrodingerOp (pairSigns t s) hc
        (∑ j : Fin (m + 1), ((-X) ^ (j : ℕ) * q ^ (j : ℕ).choose 2) •
          ∑ U ∈ s_m j,
            (⟨fun x ↦ boxM ((adelicUnitaryGroup.finitePart E (pairSigns t s)
                (adelicUnitaryGroup.onHom E s t (1, adelicUnitaryGroup.ofFinite E t
                  (ofSplitPlace E (Fin m) w hw
                    (GeneralLinearGroup.transposeMulEquiv (Fin m) (γ_m U)).unop))))⁻¹ • x),
              W.mem_range_schrodingerCombination hc (hB.comp_smul _)⟩ :
              LinearMap.range (W.schrodingerCombination (n := Fin m × Fin n) {w}))) f := by
    rw [Representation.splitHeckePolyEval_apply, map_sum,
      show ∀ (S : Finset (Fin (m + 1))) (F : Fin (m + 1) →
        W.spaceOfData (pairSigns t s) →L[ℂ] W.spaceOfData (pairSigns t s)),
        (∑ j ∈ S, F j) f = ∑ j ∈ S, F j f from fun S F ↦
          map_sum (ContinuousLinearMap.apply ℂ (W.spaceOfData (pairSigns t s)) f) F S]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Representation.splitHeckeOperator_eq hw _ hϖ hπ,
      doubleCosetOperator_minusculeDiag_apply_eq_sum hϖ hπ (Nat.le_of_lt_succ j.isLt) (s_m j)
        (fun U ↦ by simp [s_m]) γ_m (fun U _ ↦ hγ_m U)
        ((W.pairWeilRepRight s t a b h₄ h₇).comp (ofSplitPlace E (Fin m) w hw))
        ((Representation.mem_splitSphericalVectors_iff_mem_weightSpace hw).1 hf_R)]
    simp only [MonoidHom.comp_apply, map_smul, map_sum, _root_.smul_apply]
    rw [show ∀ (S : Finset _) (F : _ →
        W.spaceOfData (pairSigns t s) →L[ℂ] W.spaceOfData (pairSigns t s)),
        (∑ U ∈ S, F U) f = ∑ U ∈ S, F U f from fun S F ↦
          map_sum (ContinuousLinearMap.apply ℂ (W.spaceOfData (pairSigns t s)) f) F S]
    have hsum : ∀ U ∈ s_m j,
        (W.pairWeilRepRight s t a b h₄ h₇)
          (ofSplitPlace E (Fin m) w hw (GeneralLinearGroup.transposeMulEquiv (Fin m) (γ_m U)).unop)
          f = α ^ (j : ℕ) • W.schrodingerOp (pairSigns t s) hc
            ⟨fun x ↦ boxM ((adelicUnitaryGroup.finitePart E (pairSigns t s)
                (adelicUnitaryGroup.onHom E s t (1, adelicUnitaryGroup.ofFinite E t
                  (ofSplitPlace E (Fin m) w hw
                    (GeneralLinearGroup.transposeMulEquiv (Fin m) (γ_m U)).unop))))⁻¹ • x),
              W.mem_range_schrodingerCombination hc (hB.comp_smul _)⟩ f := fun U hU ↦ by
      obtain ⟨C, D, hC, hCD, hker⟩ := hγ_m U
      have hdet : Associated C.det (ϖ ^ (j : ℕ)) := by
        rw [← (Finset.mem_filter.1 hU).2, ← hker]
        exact associated_det_pow_finrank_residueKer hϖ hCD
      obtain ⟨u, hu⟩ := hdet.symm
      refine W.pairWeilRepRight_ofSplitPlace_eq_schrodingerOp h₄ h₇ hw hϖ hπ ha (hc := hc)
        (hB := hB) hf _ ⟨u, ?_⟩
      ext1
      have hg_det : ((GeneralLinearGroup.det
          (GeneralLinearGroup.transposeMulEquiv (Fin m) (γ_m U)).unop :
            (w.adicCompletion E)ˣ) : w.adicCompletion E) =
          (γ_m U : Matrix (Fin m) (Fin m) (w.adicCompletion E)).det := by
        simp [GeneralLinearGroup.val_det_apply, Matrix.det_transpose]
      rw [hg_det, ← hC, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← hu]
      simp [map_mul, map_pow, hπ, mul_comm]
    rw [Finset.sum_congr rfl hsum, ← Finset.smul_sum, smul_smul]
    congr 1
    rw [← neg_div, div_pow, mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero _ hα)]
  have hcard_conj : (Nat.card (𝓞 E ⧸ w.conjPlace.asIdeal) : ℂ) = q := by
    simp only [q]
    exact_mod_cast HeightOneSpectrum.natCard_quotient_asIdeal_conjPlace w
  have hRHS : qPochhammer X q k •
      (W.pairWeilRepLeft s t a b h₄ h₇).splitHeckePolyEval w.conjPlace
        (conjPlace_conjPlace_ne hw) (q ^ k * X / β) f =
      W.schrodingerOp (pairSigns t s) hc
        (qPochhammer X q k • ∑ i : Fin (n + 1),
          ((-(q ^ k * X)) ^ (i : ℕ) * q ^ (i : ℕ).choose 2) •
            ∑ V ∈ s_n i,
              (⟨fun x ↦ boxM ((adelicUnitaryGroup.finitePart E (pairSigns t s)
                  (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s
                    (ofSplitPlace E (Fin n) w hw (γ_n V)⁻¹), 1)))⁻¹ • x),
                W.mem_range_schrodingerCombination hc (hB.comp_smul _)⟩ :
                LinearMap.range (W.schrodingerCombination (n := Fin m × Fin n) {w}))) f := by
    rw [Representation.splitHeckePolyEval_apply, map_smul, map_sum,
      _root_.smul_apply,
      show ∀ (S : Finset (Fin (n + 1))) (F : Fin (n + 1) →
        W.spaceOfData (pairSigns t s) →L[ℂ] W.spaceOfData (pairSigns t s)),
        (∑ i ∈ S, F i) f = ∑ i ∈ S, F i f from fun S F ↦
          map_sum (ContinuousLinearMap.apply ℂ (W.spaceOfData (pairSigns t s)) f) F S]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Representation.splitHeckeOperator_conjPlace_apply hw hϖ hπ i hf_L,
      doubleCosetOperator_inv_minusculeDiag_apply_eq_sum hϖ hπ (Nat.le_of_lt_succ i.isLt) (s_n i)
        (fun V ↦ by simp [s_n]) γ_n (fun V _ ↦ hγ_n V)
        ((W.pairWeilRepLeft s t a b h₄ h₇).comp (ofSplitPlace E (Fin n) w hw))
        ((Representation.mem_splitSphericalVectors_iff_mem_weightSpace hw).1 hf_L)]
    simp only [MonoidHom.comp_apply, map_smul, map_sum, _root_.smul_apply, hcard_conj]
    rw [show ∀ (S : Finset _) (F : _ →
        W.spaceOfData (pairSigns t s) →L[ℂ] W.spaceOfData (pairSigns t s)),
        (∑ V ∈ S, F V) f = ∑ V ∈ S, F V f from fun S F ↦
          map_sum (ContinuousLinearMap.apply ℂ (W.spaceOfData (pairSigns t s)) f) F S]
    have hsum : ∀ V ∈ s_n i,
        (W.pairWeilRepLeft s t a b h₄ h₇) (ofSplitPlace E (Fin n) w hw (γ_n V)⁻¹) f =
          β ^ (i : ℕ) • W.schrodingerOp (pairSigns t s) hc
            ⟨fun x ↦ boxM ((adelicUnitaryGroup.finitePart E (pairSigns t s)
                (adelicUnitaryGroup.onHom E s t (adelicUnitaryGroup.ofFinite E s
                  (ofSplitPlace E (Fin n) w hw (γ_n V)⁻¹), 1)))⁻¹ • x),
              W.mem_range_schrodingerCombination hc (hB.comp_smul _)⟩ f := fun V hV ↦ by
      obtain ⟨A, B, hA, hAB, hker⟩ := hγ_n V
      have hdet : Associated A.det (ϖ ^ (i : ℕ)) := by
        rw [← (Finset.mem_filter.1 hV).2, ← hker]
        exact associated_det_pow_finrank_residueKer hϖ hAB
      obtain ⟨u, hu⟩ := hdet.symm
      refine W.pairWeilRepLeft_ofSplitPlace_eq_schrodingerOp h₄ h₇ hw hϖ hπ hb (hc := hc)
        (hB := hB) hf (γ_n V) ⟨u, ?_⟩
      ext1
      rw [GeneralLinearGroup.val_det_apply, ← hA, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det, ← hu]
      simp [map_mul, map_pow, hπ, mul_comm]
    rw [Finset.sum_congr rfl hsum, ← Finset.smul_sum, smul_smul]
    congr 1
    rw [← neg_div, div_pow, mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero _ hβ)]
  -- Phase 3: compare the two Schwartz–Bruhat functions pointwise via
  -- `heckeTransfer_matrixIndicator`.
  rw [hLHS, hRHS]
  congr 2
  refine Subtype.ext (funext fun x ↦ ?_)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, boxM, indicator_integralBox_onHom_ofSplitPlace_right,
    indicator_integralBox_onHom_ofSplitPlace_left]
  have htr := heckeTransfer_matrixIndicator (R := w.adicCompletionIntegers E)
    (K := w.adicCompletion E) (A := ℂ) hmn hϖ hπ s_m (fun j U ↦ by simp [s_m]) γ_m
    (fun j U _ ↦ hγ_m U) s_n (fun i V ↦ by simp [s_n]) γ_n (fun i V _ ↦ hγ_n V)
    (Matrix.of fun r c ↦ x (r, c) w) X
  have hq_eq : (Fintype.card (ResidueField (w.adicCompletionIntegers E)) : ℂ) = q := by
    simp only [q]
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast hres_card
  simp only [hq_eq] at htr
  simp only [Nat.choose_two_right]
  exact htr

end WeilData

end TauCeti
