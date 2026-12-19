/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.FamilySubst
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.JetPairing.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Expansion
import Mathlib.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution

/-!
# First-column coordinates under simultaneous two-sided matrix substitutions

Let `R` be a commutative ring, `Φ` a finite set of places, and consider polynomials in the entries
of `N × (p + |L|)` variable matrices `X_τ` (`τ : Φ`), with columns split as `Fin p ⊕ L`. Viewing
such a polynomial `F` as a polynomial in the first `p` columns with coefficients in
`MvPolynomial (Φ × Fin N × L) R` (`TauCeti.DualWeylModule.inFirstCols`), and pairing it via the
multi-place jet pairing with the product of standard bideterminants indexed by a family of bounded
semistandard tableaux `T : ∀ τ, BoundedSSYT N (μ τ)` gives the unnormalized first-column coordinate
`TauCeti.DualWeylModule.firstColsPairing μ hμ F T`. Over a field `K`, dividing by the product of
hook numbers gives the normalized coordinate `TauCeti.DualWeylModule.firstColsCoord μ hN hμ F T`.

Under a simultaneous two-sided substitution `X_τ ↦ A τ * X_τ * diag(1, G τ)` fixing the first `p`
columns, `inFirstCols` splits into `familyMvPolynomialSubst A G` on coefficients and
`Matrix.prodMvPolynomialMulLeft (fun τ ↦ (A τ).map C)` on the first `p` columns. Since
`prodMvPolynomialMulLeft` is adjoint in the jet pairing to `prodMvPolynomialMulLeft` of the
transposed matrices (`jetPairing_prodMvPolynomialMulLeft`), and the latter acts on products of
standard bideterminants by `prodSchurMatrix` (`prodMvPolynomialMulLeft_prod_rename_bideterminant`),
any relation `familyMvPolynomialSubst A (fun τ ↦ fromBlocks 1 0 0 (G τ)) F' = s • F` implies that
`familyMvPolynomialSubst A G` maps the Schur-matrix linear combination of the first-column
coordinates of `F'` to `s` times the first-column coordinate of `F`
(`familyMvPolynomialSubst_firstColsPairing`, `familyMvPolynomialSubst_firstColsCoord`).

## Main definitions

* `TauCeti.DualWeylModule.inFirstCols`: rewrites `MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) R` as
  polynomials in the first `p` columns over `MvPolynomial (Φ × Fin N × L) R`.
* `TauCeti.DualWeylModule.firstColsPairing`: jet pairing of `inFirstCols R F` with a product of
  standard bideterminants.
* `TauCeti.DualWeylModule.firstColsCoord`: hook-number-normalized first-column coordinate over a
  field.

## Main results

* `TauCeti.DualWeylModule.jetPairing_prodMvPolynomialMulLeft`: multi-place row-action adjointness
  in the jet pairing.
* `TauCeti.DualWeylModule.inFirstCols_comp_familyMvPolynomialSubst_fromBlocks`: splitting of
  `familyMvPolynomialSubst A (fun τ ↦ fromBlocks 1 0 0 (G τ))` under `inFirstCols`.
* `TauCeti.DualWeylModule.familyMvPolynomialSubst_firstColsPairing` and
  `TauCeti.DualWeylModule.familyMvPolynomialSubst_firstColsCoord`: Schur-matrix transformation law
  for first-column coordinates.

## Provenance

Adapted from `New.Rows.inFirstCols`, `New.Rows.firstColsCoord`, and
`New.Rows.twoSidedSubst_firstColsCoord` in
`src/New/OneLift/ComparisonOperator/DeterminantProducts.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `ℂ` to arbitrary commutative rings (`firstColsPairing`) and fields
(`firstColsCoord`).
-/

public section

open MvPolynomial Finset
open scoped Matrix

namespace TauCeti.DualWeylModule

/-! ### Multi-place row-action adjointness -/

private theorem pderiv_prodMvPolynomialMulLeft {Φ : Type*} {m m' n : Φ → Type*} {R : Type*}
    [CommSemiring R] [∀ τ, Fintype (m τ)] [∀ τ, Fintype (m' τ)]
    (g : ∀ τ : Φ, Matrix (m' τ) (m τ) R) (i : Σ τ : Φ, m τ × n τ)
    (q : MvPolynomial (Σ τ : Φ, m' τ × n τ) R) :
    pderiv i (Matrix.prodMvPolynomialMulLeft g q) =
      ∑ a : m' i.fst, g i.fst a i.snd.fst •
        Matrix.prodMvPolynomialMulLeft g (pderiv ⟨i.fst, a, i.snd.snd⟩ q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add q r hq hr => simp [hq, hr, smul_add, Finset.sum_add_distrib]
  | mul_X q j hq =>
    have hX : pderiv i (Matrix.prodMvPolynomialMulLeft g (X j)) =
        if h : j.fst = i.fst then
          if j.snd.snd = h ▸ i.snd.snd then C (g i.fst (h ▸ j.snd.fst) i.snd.fst) else 0
        else 0 := by
      rcases i with ⟨τ, r, c⟩
      rcases j with ⟨τ', r', c'⟩
      by_cases hτ : τ' = τ
      · subst hτ
        by_cases hc : c' = c <;>
          simp [Matrix.prodMvPolynomialMulLeft_X, pderiv_X, Pi.single_apply, hc, mul_ite]
      · simp [Matrix.prodMvPolynomialMulLeft_X, pderiv_X, hτ]
    simp only [map_mul, Derivation.leibniz, hq, map_add, smul_eq_mul, smul_add, hX,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rcases i with ⟨τ, r, c⟩
      rcases j with ⟨τ', r', c'⟩
      by_cases hτ : τ' = τ
      · subst hτ
        by_cases hc : c' = c <;>
          simp [pderiv_X, Pi.single_apply, hc, smul_ite, smul_eq_C_mul, mul_comm]
      · simp [pderiv_X, hτ]
    · exact Finset.sum_congr rfl fun a _ ↦ mul_smul_comm _ _ _

/-- Multi-place left multiplication by `g` on generic matrices of variables is adjoint in the jet
pairing to multi-place left multiplication by the transposed matrices `fun τ ↦ (g τ)ᵀ`. -/
theorem jetPairing_prodMvPolynomialMulLeft {Φ : Type*} {m m' n : Φ → Type*} {R : Type*}
    [CommSemiring R] [∀ τ, Fintype (m τ)] [∀ τ, Fintype (m' τ)]
    (p : MvPolynomial (Σ τ : Φ, m τ × n τ) R)
    (g : ∀ τ : Φ, Matrix (m' τ) (m τ) R)
    (q : MvPolynomial (Σ τ : Φ, m' τ × n τ) R) :
    jetPairing p (Matrix.prodMvPolynomialMulLeft g q : MvPowerSeries _ R) =
      jetPairing (Matrix.prodMvPolynomialMulLeft (fun τ ↦ (g τ)ᵀ) p) (q : MvPowerSeries _ R) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C r =>
    have h₀ : MvPolynomial.constantCoeff (Matrix.prodMvPolynomialMulLeft g q) =
        MvPolynomial.constantCoeff q := by
      have hcomp :
          (MvPolynomial.constantCoeff (σ := Σ τ : Φ, m τ × n τ) (R := R)).comp
              (Matrix.prodMvPolynomialMulLeft g).toRingHom =
            MvPolynomial.constantCoeff := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro x; simp [Matrix.prodMvPolynomialMulLeft_X]
      exact RingHom.congr_fun hcomp q
    simp only [algHom_C, algebraMap_eq, jetPairing_C, ← MvPowerSeries.coeff_zero_eq_constantCoeff,
      MvPolynomial.coeff_coe]
    exact congrArg (r * ·) h₀
  | add p r hp hr => simp only [map_add, LinearMap.add_apply, hp, hr]
  | mul_X p i hp =>
    rw [jetPairing_mul_X, MvPowerSeries.pderiv_coe, pderiv_prodMvPolynomialMulLeft, map_mul,
      Matrix.prodMvPolynomialMulLeft_X, Finset.mul_sum]
    rw [← coeToMvPowerSeries.ringHom_apply, map_sum]
    simp only [map_sum, coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_smul, map_smul, hp,
      Matrix.transpose_apply, ← smul_eq_C_mul, mul_smul_comm, LinearMap.sum_apply,
      LinearMap.smul_apply, jetPairing_mul_X, MvPowerSeries.pderiv_coe]

/-! ### First-column coordinates and their Schur-matrix transformation law -/

/-- Rewrites a polynomial in matrix entries `X (τ, i, b)` with columns `Fin p ⊕ L` as a
polynomial in the first `p` columns (`Σ _ : Φ, Fin N × Fin p`) with coefficients in
`MvPolynomial (Φ × Fin N × L) R`. -/
noncomputable def inFirstCols (R : Type*) [CommSemiring R] {Φ L : Type*} {N p : ℕ} :
    MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) R →ₐ[R]
      MvPolynomial (Σ _ : Φ, Fin N × Fin p) (MvPolynomial (Φ × Fin N × L) R) :=
  aeval fun ⟨τ, i, b⟩ ↦ Sum.elim (fun k ↦ X ⟨τ, i, k⟩) (fun l ↦ C (X (τ, i, l))) b

/-- Under `inFirstCols`, the simultaneous two-sided substitution
`X_τ ↦ A τ * X_τ * diag(1, G τ)` splits into `familyMvPolynomialSubst A G` on the coefficients
(columns `L`) followed by `Matrix.prodMvPolynomialMulLeft (fun τ ↦ (A τ).map C)` on the first
`p` columns. -/
theorem inFirstCols_comp_familyMvPolynomialSubst_fromBlocks
    {R Φ L : Type*} [CommSemiring R] [Fintype L] {N p : ℕ}
    (A : Φ → Matrix (Fin N) (Fin N) R) (G : Φ → Matrix L L R) :
    (inFirstCols R (Φ := Φ) (L := L) (N := N) (p := p)).comp
        (familyMvPolynomialSubst A fun τ ↦ Matrix.fromBlocks 1 0 0 (G τ)) =
      ((Matrix.prodMvPolynomialMulLeft fun τ ↦ (A τ).map C).restrictScalars R).comp
        ((MvPolynomial.mapAlgHom (familyMvPolynomialSubst A G)).comp (inFirstCols R)) := by
  refine MvPolynomial.algHom_ext fun ⟨τ, i, b⟩ ↦ ?_
  cases b with
  | inl k =>
    simp [inFirstCols, familyMvPolynomialSubst_X, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply, Matrix.prodMvPolynomialMulLeft_X]
  | inr l =>
    simp [inFirstCols, familyMvPolynomialSubst_X, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.prodMvPolynomialMulLeft_def]

/-- The unnormalized first-column coordinate of `F` at a family of bounded semistandard tableaux
`T : ∀ τ, BoundedSSYT N (μ τ)`: the jet pairing of `inFirstCols R F` with the product of
standard bideterminants indexed by `T`, as a polynomial in the remaining columns `L`. -/
noncomputable def firstColsPairing {R Φ L : Type*} [CommRing R] [Fintype Φ] {N p : ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (F : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) R)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ)) : MvPolynomial (Φ × Fin N × L) R :=
  jetPairing
    (∏ τ : Φ, rename (Sigma.mk τ)
      (bideterminant (MvPolynomial (Φ × Fin N × L) R) (μ τ) (hμ τ) (ssytFilling (T τ))))
    (inFirstCols R F :
      MvPowerSeries (Σ _ : Φ, Fin N × Fin p) (MvPolynomial (Φ × Fin N × L) R))

/-- **Schur-matrix transformation law for unnormalized first-column coordinates.** If the
two-sided substitution `X_τ ↦ A τ * X_τ * diag(1, G τ)` sends `F'` to `s • F`, then
`familyMvPolynomialSubst A G` sends the Schur-matrix combination of the first-column pairings of
`F'` to `s` times the first-column pairing of `F`. -/
theorem familyMvPolynomialSubst_firstColsPairing
    {R Φ L : Type*} [CommRing R] [Fintype Φ] [DecidableEq Φ] [Fintype L] {N p : ℕ}
    (A : Φ → Matrix (Fin N) (Fin N) R) (G : Φ → Matrix L L R)
    {F F' : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) R} {s : R}
    (h_subst : familyMvPolynomialSubst A (fun τ ↦ Matrix.fromBlocks 1 0 0 (G τ)) F' = s • F)
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ)) :
    familyMvPolynomialSubst A G
        (∑ U : ∀ τ, BoundedSSYT N (μ τ),
          prodSchurMatrix μ (fun τ ↦ (A τ)ᵀ) T U • firstColsPairing μ hμ F' U) =
      s • firstColsPairing μ hμ F T := by
  let S := MvPolynomial (Φ × Fin N × L) R
  let φ : S →+* S := (familyMvPolynomialSubst A G).toRingHom
  let b : (∀ τ, BoundedSSYT N (μ τ)) → MvPolynomial (Σ _ : Φ, Fin N × Fin p) S := fun U ↦
    ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant S (μ τ) (hμ τ) (ssytFilling (U τ)))
  have hmap_b (U : ∀ τ, BoundedSSYT N (μ τ)) : MvPolynomial.map φ (b U) = b U := by
    simp only [b, map_prod, map_rename, map_bideterminant]
  have hpass (U : ∀ τ, BoundedSSYT N (μ τ)) :
      familyMvPolynomialSubst A G (firstColsPairing μ hμ F' U) =
        jetPairing (b U) (MvPolynomial.map φ (inFirstCols R F') : MvPowerSeries _ S) := by
    change φ (jetPairing (b U) (inFirstCols R F' : MvPowerSeries _ S)) = _
    rw [map_jetPairing, hmap_b U]
    exact congrArg (jetPairing (b U))
      (MvPowerSeries.ext fun d ↦ by simp [MvPowerSeries.coeff_map, MvPolynomial.coeff_map])
  have hschur :
      Matrix.prodMvPolynomialMulLeft (fun τ ↦ ((A τ).map (C (σ := Φ × Fin N × L)))ᵀ) (b T) =
        ∑ U : ∀ τ, BoundedSSYT N (μ τ),
          (C (prodSchurMatrix μ (fun τ ↦ (A τ)ᵀ) T U) : S) • b U := by
    rw [prodMvPolynomialMulLeft_prod_rename_bideterminant]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    congr 1
    have hmap := congrArg (fun M ↦ M T U)
      (prodSchurMatrix_map μ (C (R := R) (σ := Φ × Fin N × L)) (fun τ ↦ (A τ)ᵀ))
    simpa [Matrix.transpose_map] using hmap.symm
  have hadj : s • firstColsPairing μ hμ F T =
      ∑ U : ∀ τ, BoundedSSYT N (μ τ),
        prodSchurMatrix μ (fun τ ↦ (A τ)ᵀ) T U •
          jetPairing (b U) (MvPolynomial.map φ (inFirstCols R F') : MvPowerSeries _ S) := by
    have h1 : s • firstColsPairing μ hμ F T = firstColsPairing μ hμ (s • F) T := by
      rw [smul_eq_C_mul, ← smul_eq_mul]
      change (C s : S) • jetPairing (b T) (inFirstCols R F : MvPowerSeries _ S) =
        jetPairing (b T) (inFirstCols R (s • F) : MvPowerSeries _ S)
      rw [map_smul, ← LinearMap.map_smul]
      exact congrArg (jetPairing (b T))
        (MvPowerSeries.ext fun d ↦ by simp [← smul_eq_C_mul])
    rw [h1, ← h_subst, firstColsPairing, ← AlgHom.comp_apply,
      inFirstCols_comp_familyMvPolynomialSubst_fromBlocks]
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, MvPolynomial.mapAlgHom_apply]
    change jetPairing (b T)
      (Matrix.prodMvPolynomialMulLeft (fun τ ↦ (A τ).map C)
        (MvPolynomial.map φ (inFirstCols R F')) : MvPowerSeries _ S) = _
    rw [jetPairing_prodMvPolynomialMulLeft, hschur, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, ← smul_eq_C_mul]
  rw [hadj, map_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [map_smul, hpass U]

/-- The hook-number-normalized first-column coordinate of `F` over a field `K`:
`firstColsPairing μ hμ F T` divided by the product of hook numbers `∏ τ, hookNumber K (μ τ)`. -/
noncomputable def firstColsCoord {K Φ L : Type*} [Field K] [Fintype Φ] {N p : ℕ}
    (μ : Φ → YoungDiagram) (hN : ∀ τ, (μ τ).colLen 0 ≤ N) (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (F : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) K)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ)) : MvPolynomial (Φ × Fin N × L) K :=
  (∏ τ : Φ, hookNumber K (μ τ) (hN τ) (hμ τ))⁻¹ • firstColsPairing μ hμ F T

/-- **Schur-matrix transformation law for normalized first-column coordinates.** Over a field `K`,
if `familyMvPolynomialSubst A (fun τ ↦ fromBlocks 1 0 0 (G τ)) F' = s • F`, then
`familyMvPolynomialSubst A G` sends the Schur-matrix combination of the normalized first-column
coordinates of `F'` to `s` times the normalized first-column coordinate of `F`. -/
theorem familyMvPolynomialSubst_firstColsCoord
    {K Φ L : Type*} [Field K] [Fintype Φ] [DecidableEq Φ] [Fintype L] {N p : ℕ}
    (A : Φ → Matrix (Fin N) (Fin N) K) (G : Φ → Matrix L L K)
    {F F' : MvPolynomial (Φ × Fin N × (Fin p ⊕ L)) K} {s : K}
    (h_subst : familyMvPolynomialSubst A (fun τ ↦ Matrix.fromBlocks 1 0 0 (G τ)) F' = s • F)
    (μ : Φ → YoungDiagram) (hN : ∀ τ, (μ τ).colLen 0 ≤ N) (hμ : ∀ τ, (μ τ).colLen 0 ≤ p)
    (T : ∀ τ : Φ, BoundedSSYT N (μ τ)) :
    familyMvPolynomialSubst A G
        (∑ U : ∀ τ, BoundedSSYT N (μ τ),
          prodSchurMatrix μ (fun τ ↦ (A τ)ᵀ) T U • firstColsCoord μ hN hμ F' U) =
      s • firstColsCoord μ hN hμ F T := by
  simp only [firstColsCoord, smul_comm _ (∏ τ : Φ, hookNumber K (μ τ) (hN τ) (hμ τ))⁻¹,
    ← Finset.smul_sum, map_smul, familyMvPolynomialSubst_firstColsPairing A G h_subst μ hμ T]

end TauCeti.DualWeylModule
