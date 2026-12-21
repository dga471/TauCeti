/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel.Operator
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.LinearAlgebra.Submodule.CardFinrank
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic

/-!
# The `q`-binomial transfer identity for minuscule Hecke operators on rectangular matrices

Let `R` be a discrete valuation ring with fraction field `K`, uniformizer `ϖ` with image `π : Kˣ`,
finite residue field `k` of cardinality `q`, and `K₀ = GL_n(R)`. For each `j`-dimensional subspace
`U ⊆ kⁿ` choose `γ_U ∈ GL_n(K)` represented by an integral matrix `A` with `A B = ϖ • 1` for an
integral `B` and `A.residueKer = U`.

1. The inverses `(γ_U)⁻¹` form a left coset system for `K₀ (η_j)⁻¹ K₀`, giving
   `[K₀ (η_j)⁻¹ K₀] v = ∑_{dim U = j} ρ((γ_U)⁻¹) v` on `K₀`-invariant vectors
   (`HeckeRing.GLn.doubleCosetOperator_inv_minusculeDiag_apply_eq_sum`).
2. For an integral `m × n` matrix `M` over `R` with reduction `M_bar` of rank `r`:
   - `(γ_Uᵀ)⁻¹ * M` is integral over `R` iff `U ≤ ker M_barᵀ` (which has dimension `m - r`);
   - `M * (γ_V)⁻¹` is integral over `R` iff `V ≤ ker M_bar` (which has dimension `n - r`).
   For a non-integral `M ∈ M_{m×n}(K)`, neither `(γ_Uᵀ)⁻¹ * M` nor `M * (γ_V)⁻¹` can be integral.
3. Weighting the indicator of `M_{m×n}(R)` by `(-X)^j q^{j(j-1)/2}` and summing over `j` evaluates
   to `qPochhammer X q (m - r)` on the `GL_m` side and `qPochhammer (q^k X) q (n - r)` on the
   `GL_n` side. When `m = n + k`, the `q`-Pochhammer addition law `qPochhammer_add` gives the
   pointwise transfer identity `HeckeRing.GLn.heckeTransfer_matrixIndicator`.

## Main results

* `HeckeRing.GLn.isCosetSystem_inv_minusculeDiag_reps`: `(γ_U)⁻¹` is a left coset system for
  `K₀ (minusculeDiag π n j)⁻¹ K₀`.
* `HeckeRing.GLn.doubleCosetOperator_inv_minusculeDiag_apply_eq_sum`:
  `[K₀ (minusculeDiag π n j)⁻¹ K₀] v = ∑_{U ∈ s} ρ((γ_U)⁻¹) v` on `K₀`-invariant vectors.
* `HeckeRing.GLn.range_mulVecLin_map_residue_eq_residueKer`: `A * B = ϖ • 1` implies
  `range (B_bar) = ker (Ā)`.
* `HeckeRing.GLn.heckeTransfer_matrixIndicator`: for `m = n + k` and every
  `M : Matrix (Fin m) (Fin n) K`, the `GL_m` Hecke polynomial sum on
  `1_{M_{m×n}(R)} ((γ_Uᵀ)⁻¹ * M)` equals `qPochhammer X q k` times the `GL_n` inverse Hecke
  polynomial sum at `q^k X` on `1_{M_{m×n}(R)} (M * (γ_V)⁻¹)`.

## References

* Adapted from the local `q`-binomial subspace calculation in
  `grh/src/Lib/Weil/Unramified/HeckeTransfer.lean` of
  [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Matrix Module IsLocalRing DoubleCoset Finset TauCeti

namespace HeckeRing.GLn

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K]
  [Algebra R K] {ϖ : R} {π : Kˣ}

/-! ### Left coset system for the inverse minuscule double coset -/

/-- The inverses `(γ_U)⁻¹` of the residue-kernel representatives form a left coset system for the
inverse minuscule double coset `K₀ (minusculeDiag π n j)⁻¹ K₀`. -/
theorem isCosetSystem_inv_minusculeDiag_reps {n : ℕ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {j : ℕ} (hj : j ≤ n)
    (γ : Submodule (ResidueField R) (Fin n → ResidueField R) → GL (Fin n) K)
    (hγ : ∀ (U : Submodule (ResidueField R) (Fin n → ResidueField R)),
      finrank (ResidueField R) U = j →
      ∃ A B : Matrix (Fin n) (Fin n) R,
        A.map (algebraMap R K) = (γ U : Matrix (Fin n) (Fin n) K) ∧
          A * B = ϖ • 1 ∧ A.residueKer = U) :
    Subgroup.IsCosetSystem (integralGL R K (Fin n)) (integralGL R K (Fin n))
      (minusculeDiag π n j)⁻¹
      fun U : {U : Submodule (ResidueField R) (Fin n → ResidueField R) //
          finrank (ResidueField R) U = j} ↦ (γ U)⁻¹ := by
  have hinj := IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ
  set K₀ := integralGL R K (Fin n)
  have hmem_inv (g : GL (Fin n) K) :
      g ∈ doubleCoset (minusculeDiag π n j)⁻¹ K₀ K₀ ↔
        g⁻¹ ∈ doubleCoset (minusculeDiag π n j) K₀ K₀ := by
    simp only [mem_doubleCoset]
    constructor <;> rintro ⟨k₁, hk₁, k₂, hk₂, h⟩
    · refine ⟨k₂⁻¹, K₀.inv_mem hk₂, k₁⁻¹, K₀.inv_mem hk₁, ?_⟩
      rw [h]; group
    · refine ⟨k₂⁻¹, K₀.inv_mem hk₂, k₁⁻¹, K₀.inv_mem hk₁, ?_⟩
      have h' := congrArg Inv.inv h
      simpa [mul_assoc] using h'
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun g hg ↦ ?_, fun ⟨U, hU⟩ ⟨U', hU'⟩ h ↦ Subtype.ext ?_⟩
  · -- Each `(γ_U)⁻¹` lies in `K₀ η_j⁻¹ K₀` because `γ_U ∈ K₀ η_j K₀`.
    obtain ⟨A, B, hA, hAB, hker⟩ := hγ U hU
    rw [hmem_inv, inv_inv, mem_doubleCoset_minusculeDiag_iff hϖ hπ hj]
    refine ⟨A, B, hA, hAB, ?_⟩
    have hdet := associated_det_pow_finrank_residueKer hϖ hAB
    rwa [hker, hU] at hdet
  · -- Every `g ∈ K₀ η_j⁻¹ K₀` lies in `(γ_U)⁻¹ K₀` for `U = (g⁻¹).residueKer`.
    obtain ⟨A', B', hA', hAB', hdet⟩ :=
      (mem_doubleCoset_minusculeDiag_iff hϖ hπ hj g⁻¹).1 ((hmem_inv g).1 hg)
    have hU : finrank (ResidueField R) A'.residueKer = j :=
      finrank_residueKer_eq_of_associated_det hϖ hAB' hdet
    obtain ⟨A, B, hA, hAB, hker⟩ := hγ _ hU
    refine Set.mem_iUnion.2 ⟨⟨_, hU⟩, (mem_leftCoset_iff _).2 (SetLike.mem_coe.2 ?_)⟩
    have hinv_mem : g⁻¹ * (γ A'.residueKer)⁻¹ ∈ K₀ := by
      rw [mul_inv_mem_integralGL_iff_residueKer_eq hϖ hinj hA' hAB' hA hAB, hker]
    simpa [mul_assoc] using K₀.inv_mem hinv_mem
  · -- Distinct subspaces yield distinct left cosets `(γ_U)⁻¹ K₀`.
    obtain ⟨A, B, hA, hAB, rfl⟩ := hγ U hU
    obtain ⟨A', B', hA', hAB', rfl⟩ := hγ U' hU'
    have h' : γ A.residueKer * (γ A'.residueKer)⁻¹ ∈ K₀ := by
      simpa using QuotientGroup.eq.mp h
    rw [mul_inv_mem_integralGL_iff_residueKer_eq hϖ hinj hA hAB hA' hAB'] at h'
    exact h'

/-- **`[K₀ η_j⁻¹ K₀]` as a sum over subspaces.** On a `K₀`-invariant vector `v` of a representation
`ρ` of `GL_n(K)`, the double coset operator of `K₀ (minusculeDiag π n j)⁻¹ K₀` equals
`∑_{U ∈ s} ρ((γ_U)⁻¹) v` over the `j`-dimensional subspaces `U` of `kⁿ`. -/
theorem doubleCosetOperator_inv_minusculeDiag_apply_eq_sum {n : ℕ} {S V : Type*} [CommSemiring S]
    [AddCommMonoid V] [Module S V] (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) {j : ℕ}
    (hj : j ≤ n) (s : Finset (Submodule (ResidueField R) (Fin n → ResidueField R)))
    (hs : ∀ U, U ∈ s ↔ finrank (ResidueField R) U = j)
    (γ : Submodule (ResidueField R) (Fin n → ResidueField R) → GL (Fin n) K)
    (hγ : ∀ U ∈ s, ∃ A B : Matrix (Fin n) (Fin n) R,
      A.map (algebraMap R K) = (γ U : Matrix (Fin n) (Fin n) K) ∧
        A * B = ϖ • 1 ∧ A.residueKer = U)
    (ρ : Representation S (GL (Fin n) K) V) {v : V}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n j)⁻¹ v =
      ∑ U ∈ s, ρ (γ U)⁻¹ v := by
  have hsys := isCosetSystem_inv_minusculeDiag_reps hϖ hπ hj γ fun U hU ↦ hγ U ((hs U).2 hU)
  rw [Representation.doubleCosetOperator_apply_eq_finsum_of_isCosetSystem
    (hsys.comp_equiv (Equiv.subtypeEquivRight hs)) hv, finsum_eq_sum_of_fintype]
  exact Finset.sum_coe_sort s fun U ↦ ρ (γ U)⁻¹ v

/-! ### Subspace integrality criteria and `q`-binomial matrix transfer -/

/-- If `A * B = ϖ • 1` over a DVR `R` with uniformizer `ϖ`, then `B * A = ϖ • 1` and
`range (B_bar) = ker (Ā)`. -/
theorem range_mulVecLin_map_residue_eq_residueKer {n : ℕ} (hϖ : Irreducible ϖ)
    {A B : Matrix (Fin n) (Fin n) R} (hAB : A * B = ϖ • 1) :
    LinearMap.range (B.map (residue R)).mulVecLin = A.residueKer := by
  -- First deduce `B * A = ϖ • 1` by passing to `FractionRing R`.
  have hBA : B * A = ϖ • 1 := by
    let f := algebraMap R (FractionRing R)
    have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
    have hfϖ : f ϖ ≠ 0 := (map_ne_zero_iff f hf).2 hϖ.ne_zero
    have hmul : A.map f * ((f ϖ)⁻¹ • B.map f) = 1 := by
      have hAB' : A.map f * B.map f = f ϖ • (1 : Matrix (Fin n) (Fin n) (FractionRing R)) := by
        ext a b
        have := congrArg (fun Z : Matrix (Fin n) (Fin n) R ↦ f (Z a b)) hAB
        by_cases h : a = b <;>
          simpa [Matrix.mul_apply, map_sum, map_mul, Matrix.one_apply, h] using this
      rw [Matrix.mul_smul, hAB', smul_smul, inv_mul_cancel₀ hfϖ, one_smul]
    have hcomm := mul_eq_one_comm.1 hmul
    rw [Matrix.smul_mul] at hcomm
    have hscaled := congrArg (fun Z ↦ f ϖ • Z) hcomm
    rw [smul_smul, mul_inv_cancel₀ hfϖ, one_smul, ← Matrix.map_mul] at hscaled
    ext a b
    apply hf
    have := congrFun (congrFun hscaled a) b
    by_cases h : a = b <;>
      simpa [Matrix.smul_apply, Matrix.one_apply, map_mul, h] using this
  -- `A_bar * B_bar = 0` gives `range B_bar ≤ ker Ā`; compare dimensions via `det A * det B = ϖ^n`.
  have hle : LinearMap.range (B.map (residue R)).mulVecLin ≤ A.residueKer := by
    rintro _ ⟨v, rfl⟩
    have hϖ0 : residue R ϖ = 0 :=
      (IsLocalRing.residue_eq_zero_iff ϖ).2 ((IsLocalRing.mem_maximalIdeal ϖ).2 hϖ.not_isUnit)
    have hAB0 : A.map (residue R) * B.map (residue R) = 0 := by
      ext a b
      have := congrArg (fun Z : Matrix (Fin n) (Fin n) R ↦ residue R (Z a b)) hAB
      simpa [Matrix.mul_apply, map_sum, map_mul, hϖ0] using this
    rw [mem_residueKer, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hAB0, Matrix.zero_mulVec]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hdet_sum : finrank (ResidueField R) A.residueKer +
      finrank (ResidueField R) B.residueKer = n := by
    have hA := associated_det_pow_finrank_residueKer hϖ hAB
    have hB := associated_det_pow_finrank_residueKer hϖ hBA
    have hprod : Associated (A.det * B.det) (ϖ ^ n) := by
      have h := congrArg Matrix.det hAB
      rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin] at h
      rw [h]
    have hpow : Associated (ϖ ^ (finrank (ResidueField R) A.residueKer +
        finrank (ResidueField R) B.residueKer)) (ϖ ^ n) := by
      rw [pow_add]
      exact (hA.symm.mul_mul hB.symm).trans hprod
    exact le_antisymm ((pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).mp hpow.dvd)
      ((pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).mp hpow.symm.dvd)
  have hnull := LinearMap.finrank_range_add_finrank_ker (B.map (residue R)).mulVecLin
  rw [← residueKer_def, finrank_fintype_fun_eq_card, Fintype.card_fin] at hnull
  omega

/-- For an integral matrix `M₀` over `R` and a residue-kernel representative `γ` with
`C * D = ϖ • 1` and `C.residueKer = U`, `(γᵀ)⁻¹ * M₀` is integral over `R` if and only if
`U ≤ ker M_bar₀ᵀ`. -/
theorem transpose_inv_mul_mem_range_iff {m n : ℕ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {γ : GL (Fin m) K} {C D : Matrix (Fin m) (Fin m) R}
    (hC : C.map (algebraMap R K) = (γ : Matrix (Fin m) (Fin m) K)) (hCD : C * D = ϖ • 1)
    (M₀ : Matrix (Fin m) (Fin n) R) :
    (∀ a b, ((((GeneralLinearGroup.transposeMulEquiv (Fin m) γ).unop⁻¹ : GL (Fin m) K) :
        Matrix (Fin m) (Fin m) K) * M₀.map (algebraMap R K)) a b ∈ (algebraMap R K).range) ↔
      C.residueKer ≤ LinearMap.ker (M₀.map (residue R))ᵀ.mulVecLin := by
  have hinj := IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ
  have hdiv (x : R) :
      (π⁻¹ : K) * algebraMap R K x ∈ (algebraMap R K).range ↔ residue R x = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, hinj ?_⟩
      rw [map_mul, hπ]
      have := congrArg (fun z : K ↦ (π : K) * z) hy
      simpa [← mul_assoc] using this.symm
    · rintro ⟨y, rfl⟩
      exact ⟨y, by rw [map_mul, hπ, ← mul_assoc, inv_mul_cancel₀ π.ne_zero, one_mul]⟩
  -- Express `(γᵀ)⁻¹` as `π⁻¹ • Dᵀ`.
  have hinv_eq :
      (((GeneralLinearGroup.transposeMulEquiv (Fin m) γ).unop⁻¹ : GL (Fin m) K) :
        Matrix (Fin m) (Fin m) K) = (π⁻¹ : K) • (Dᵀ.map (algebraMap R K)) := by
    have hC' : (((GeneralLinearGroup.transposeMulEquiv (Fin m) γ).unop : GL (Fin m) K) :
        Matrix (Fin m) (Fin m) K) = Cᵀ.map (algebraMap R K) := by
      ext a b
      have := congrFun (congrFun hC b) a
      simpa [GeneralLinearGroup.transposeMulEquiv] using this.symm
    have hCD' : C.map (algebraMap R K) * D.map (algebraMap R K) =
        (π : K) • (1 : Matrix (Fin m) (Fin m) K) := by
      ext a b
      have := congrArg (fun Z : Matrix (Fin m) (Fin m) R ↦ algebraMap R K (Z a b)) hCD
      by_cases h : a = b <;>
        simpa [Matrix.mul_apply, map_sum, map_mul, hπ, Matrix.one_apply, h] using this
    have hmulK : C.map (algebraMap R K) * ((π⁻¹ : K) • D.map (algebraMap R K)) = 1 := by
      rw [Matrix.mul_smul, hCD', smul_smul, inv_mul_cancel₀ π.ne_zero, one_smul]
    have hcommK := mul_eq_one_comm.1 hmulK
    have hmulT : Cᵀ.map (algebraMap R K) * ((π⁻¹ : K) • Dᵀ.map (algebraMap R K)) = 1 := by
      have ht := congrArg Matrix.transpose hcommK
      rw [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one,
        ← Matrix.transpose_map, ← Matrix.transpose_map] at ht
      exact ht
    calc (((GeneralLinearGroup.transposeMulEquiv (Fin m) γ).unop⁻¹ : GL (Fin m) K) :
            Matrix (Fin m) (Fin m) K)
        = (((GeneralLinearGroup.transposeMulEquiv (Fin m) γ).unop⁻¹ : GL (Fin m) K) :
            Matrix (Fin m) (Fin m) K) * 1 := (Matrix.mul_one _).symm
      _ = _ := by
          rw [← hmulT, ← hC', ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, Matrix.one_mul]
  rw [hinv_eq, Matrix.smul_mul, ← Matrix.map_mul]
  have hint_iff :
      (∀ a b, ((π⁻¹ : K) • (Dᵀ * M₀).map (algebraMap R K)) a b ∈ (algebraMap R K).range) ↔
        (Dᵀ * M₀).map (residue R) = 0 := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, hdiv, ← Matrix.ext_iff,
      Matrix.zero_apply]
  rw [hint_iff, Matrix.map_mul, ← Matrix.transpose_map,
    ← range_mulVecLin_map_residue_eq_residueKer hϖ hCD]
  constructor
  · rintro h0 _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have ht := congrArg Matrix.transpose h0
    rw [Matrix.transpose_mul, Matrix.transpose_map, Matrix.transpose_transpose,
      Matrix.transpose_zero] at ht
    simpa [Matrix.mulVec_mulVec, ← Matrix.transpose_map] using
      congrFun (congrArg Matrix.mulVec ht) v
  · intro hle
    have hT0 : (M₀.map (residue R))ᵀ * D.map (residue R) = 0 := by
      ext a b
      have hv : (D.map (residue R)).mulVecLin (Pi.single b 1) ∈
          LinearMap.ker (M₀.map (residue R))ᵀ.mulVecLin := hle ⟨Pi.single b 1, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec] at hv
      simpa [Matrix.mulVec_single] using congrFun hv a
    have ht := congrArg Matrix.transpose hT0
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero,
      ← Matrix.transpose_map] at ht

/-- For an integral matrix `M₀` over `R` and a residue-kernel representative `γ` with
`C * D = ϖ • 1` and `C.residueKer = V`, `M₀ * γ⁻¹` is integral over `R` if and only if
`V ≤ ker M_bar₀`. -/
theorem mul_inv_mem_range_iff {m n : ℕ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {γ : GL (Fin n) K} {C D : Matrix (Fin n) (Fin n) R}
    (hC : C.map (algebraMap R K) = (γ : Matrix (Fin n) (Fin n) K)) (hCD : C * D = ϖ • 1)
    (M₀ : Matrix (Fin m) (Fin n) R) :
    (∀ a b, (M₀.map (algebraMap R K) * ((γ⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) a b ∈
        (algebraMap R K).range) ↔
      C.residueKer ≤ LinearMap.ker (M₀.map (residue R)).mulVecLin := by
  have hinj := IsDiscreteValuationRing.injective_algebraMap_of_irreducible hϖ hπ
  have hdiv (x : R) :
      (π⁻¹ : K) * algebraMap R K x ∈ (algebraMap R K).range ↔ residue R x = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, hinj ?_⟩
      rw [map_mul, hπ]
      have := congrArg (fun z : K ↦ (π : K) * z) hy
      simpa [← mul_assoc] using this.symm
    · rintro ⟨y, rfl⟩
      exact ⟨y, by rw [map_mul, hπ, ← mul_assoc, inv_mul_cancel₀ π.ne_zero, one_mul]⟩
  -- Express `γ⁻¹` as `π⁻¹ • D`.
  have hinv_eq : ((γ⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (π⁻¹ : K) • (D.map (algebraMap R K)) := by
    have hCD' : C.map (algebraMap R K) * D.map (algebraMap R K) =
        (π : K) • (1 : Matrix (Fin n) (Fin n) K) := by
      ext a b
      have := congrArg (fun Z : Matrix (Fin n) (Fin n) R ↦ algebraMap R K (Z a b)) hCD
      by_cases h : a = b <;>
        simpa [Matrix.mul_apply, map_sum, map_mul, hπ, Matrix.one_apply, h] using this
    have hmul : (γ : Matrix (Fin n) (Fin n) K) * ((π⁻¹ : K) • D.map (algebraMap R K)) = 1 := by
      rw [← hC, Matrix.mul_smul, hCD', smul_smul, inv_mul_cancel₀ π.ne_zero, one_smul]
    calc ((γ⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
        = ((γ⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * 1 := (Matrix.mul_one _).symm
      _ = _ := by
          rw [← hmul, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, Matrix.one_mul]
  rw [hinv_eq, Matrix.mul_smul, ← Matrix.map_mul]
  have hint_iff :
      (∀ a b, ((π⁻¹ : K) • (M₀ * D).map (algebraMap R K)) a b ∈ (algebraMap R K).range) ↔
        (M₀ * D).map (residue R) = 0 := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, hdiv, ← Matrix.ext_iff,
      Matrix.zero_apply]
  rw [hint_iff, Matrix.map_mul, ← range_mulVecLin_map_residue_eq_residueKer hϖ hCD]
  constructor
  · rintro h0 _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
  · intro hle
    ext a b
    have hv : (D.map (residue R)).mulVecLin (Pi.single b 1) ∈
        LinearMap.ker (M₀.map (residue R)).mulVecLin := hle ⟨Pi.single b 1, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec] at hv
    simpa [Matrix.mulVec_single] using congrFun hv a

/-- **Pointwise `q`-binomial transfer on rectangular matrices.** Let `m = n + k`, let `s_m j` and
`s_n i` be the finite sets of `j`-dimensional subspaces of `k^m` and `i`-dimensional subspaces of
`k^n`, and let `γ_m`, `γ_n` be residue-kernel representatives. For every matrix
`M : Matrix (Fin m) (Fin n) K` and every `X` in a commutative ring `A`, the `GL_m` Hecke
polynomial sum of `1_{M_{m×n}(R)} ((γ_m U)ᵀ⁻¹ * M)` equals `qPochhammer X q k` times the `GL_n`
inverse Hecke polynomial sum at `q^k * X` of `1_{M_{m×n}(R)} (M * (γ_n V)⁻¹)`. -/
theorem heckeTransfer_matrixIndicator {A : Type*} [CommRing A] [Fintype (ResidueField R)]
    {m n k : ℕ} (hk : m = n + k) (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (s_m : Fin (m + 1) → Finset (Submodule (ResidueField R) (Fin m → ResidueField R)))
    (hs_m : ∀ j U, U ∈ s_m j ↔ finrank (ResidueField R) U = j)
    (γ_m : Submodule (ResidueField R) (Fin m → ResidueField R) → GL (Fin m) K)
    (hγ_m : ∀ j, ∀ U ∈ s_m j, ∃ C D : Matrix (Fin m) (Fin m) R,
      C.map (algebraMap R K) = (γ_m U : Matrix (Fin m) (Fin m) K) ∧
        C * D = ϖ • 1 ∧ C.residueKer = U)
    (s_n : Fin (n + 1) → Finset (Submodule (ResidueField R) (Fin n → ResidueField R)))
    (hs_n : ∀ i V, V ∈ s_n i ↔ finrank (ResidueField R) V = i)
    (γ_n : Submodule (ResidueField R) (Fin n → ResidueField R) → GL (Fin n) K)
    (hγ_n : ∀ i, ∀ V ∈ s_n i, ∃ C D : Matrix (Fin n) (Fin n) R,
      C.map (algebraMap R K) = (γ_n V : Matrix (Fin n) (Fin n) K) ∧
        C * D = ϖ • 1 ∧ C.residueKer = V)
    (M : Matrix (Fin m) (Fin n) K) (X : A) :
    let q : A := (Fintype.card (ResidueField R) : A)
    let intMat : Set (Matrix (Fin m) (Fin n) K) :=
      {N | ∀ a b, N a b ∈ (algebraMap R K).range}
    (∑ j : Fin (m + 1), (-X) ^ (j : ℕ) * q ^ ((j : ℕ) * ((j : ℕ) - 1) / 2) *
      ∑ U ∈ s_m j, intMat.indicator (fun _ ↦ (1 : A))
        ((((GeneralLinearGroup.transposeMulEquiv (Fin m) (γ_m U)).unop⁻¹ : GL (Fin m) K) :
          Matrix (Fin m) (Fin m) K) * M)) =
      qPochhammer X q k *
        ∑ i : Fin (n + 1), (-(q ^ k * X)) ^ (i : ℕ) * q ^ ((i : ℕ) * ((i : ℕ) - 1) / 2) *
          ∑ V ∈ s_n i, intMat.indicator (fun _ ↦ (1 : A))
            (M * (((γ_n V)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) := by
  classical
  intro q intMat
  -- Case 1: `M` is not integral; both sides vanish because `γ_m U` and `γ_n V` are integral.
  by_cases hM : M ∈ intMat
  swap
  · have hL0 (j : Fin (m + 1)) :
        ∑ U ∈ s_m j, intMat.indicator (fun _ ↦ (1 : A))
          ((((GeneralLinearGroup.transposeMulEquiv (Fin m) (γ_m U)).unop⁻¹ : GL (Fin m) K) :
            Matrix (Fin m) (Fin m) K) * M) = 0 := by
      refine Finset.sum_eq_zero fun U hU ↦ Set.indicator_of_notMem (fun hmem ↦ hM ?_) _
      obtain ⟨C, _, hC, _, _⟩ := hγ_m j U hU
      have hmul_eq : M =
          (((GeneralLinearGroup.transposeMulEquiv (Fin m) (γ_m U)).unop : GL (Fin m) K) :
            Matrix (Fin m) (Fin m) K) *
            ((((GeneralLinearGroup.transposeMulEquiv (Fin m) (γ_m U)).unop⁻¹ : GL (Fin m) K) :
              Matrix (Fin m) (Fin m) K) * M) := by
        rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
      intro a b
      rw [hmul_eq, Matrix.mul_apply]
      refine Subring.sum_mem (algebraMap R K).range fun c _ ↦ Subring.mul_mem _ ?_ (hmem c b)
      have hentry :
          (((GeneralLinearGroup.transposeMulEquiv (Fin m) (γ_m U)).unop : GL (Fin m) K) :
            Matrix (Fin m) (Fin m) K) a c = algebraMap R K (C c a) := by
        have := congrFun (congrFun hC c) a
        simpa [GeneralLinearGroup.transposeMulEquiv] using this.symm
      exact hentry ▸ ⟨C c a, rfl⟩
    have hR0 (i : Fin (n + 1)) :
        ∑ V ∈ s_n i, intMat.indicator (fun _ ↦ (1 : A))
          (M * (((γ_n V)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) = 0 := by
      refine Finset.sum_eq_zero fun V hV ↦ Set.indicator_of_notMem (fun hmem ↦ hM ?_) _
      obtain ⟨C, _, hC, _, _⟩ := hγ_n i V hV
      have hmul_eq : M =
          (M * (((γ_n V)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) *
            ((γ_n V : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
        rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
      intro a b
      rw [hmul_eq, Matrix.mul_apply]
      refine Subring.sum_mem (algebraMap R K).range fun c _ ↦ Subring.mul_mem _ (hmem a c) ?_
      have hentry : ((γ_n V : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) c b =
          algebraMap R K (C c b) := by
        have := congrFun (congrFun hC c) b
        simpa using this.symm
      exact hentry ▸ ⟨C c b, rfl⟩
    simp only [hL0, hR0, mul_zero, Finset.sum_const_zero]
  -- Case 2: `M` is integral; lift `M = M₀.map (algebraMap R K)` and count subspaces of
  -- `ker M_bar₀ᵀ` and `ker M_bar₀`.
  choose M₀' hM₀ using hM
  let M₀ : Matrix (Fin m) (Fin n) R := Matrix.of M₀'
  have hM_map : M = M₀.map (algebraMap R K) := by ext a b; exact (hM₀ a b).symm
  let Mbar : Matrix (Fin m) (Fin n) (ResidueField R) := M₀.map (residue R)
  set r : ℕ := finrank (ResidueField R) (LinearMap.range Mbar.mulVecLin)
  have hcard_le (d : ℕ) (W : Submodule (ResidueField R) (Fin d → ResidueField R)) (j : ℕ)
      (s : Finset (Submodule (ResidueField R) (Fin d → ResidueField R)))
      (hs : ∀ U, U ∈ s ↔ finrank (ResidueField R) U = j) :
      ((s.filter fun U ↦ U ≤ W).card : A) =
        gaussianBinomial q (finrank (ResidueField R) W) j := by
    let e : {U : Submodule (ResidueField R) (Fin d → ResidueField R) // U ∈ s.filter (· ≤ W)} ≃
        {U : Submodule (ResidueField R) W // finrank (ResidueField R) U = j} :=
      { toFun := fun ⟨U, hU⟩ ↦
          ⟨U.comap W.subtype, by
            rw [Finset.mem_filter] at hU
            have hmap : (U.comap W.subtype).map W.subtype = U :=
              Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hU.2)
            rw [← (hs U).1 hU.1, ← hmap, Submodule.finrank_map_subtype_eq]
            rw [Submodule.comap_map_eq_of_injective W.injective_subtype]⟩
        invFun := fun ⟨U, hU⟩ ↦
          ⟨U.map W.subtype, Finset.mem_filter.2
            ⟨(hs _).2 (by rw [Submodule.finrank_map_subtype_eq, hU]),
              Submodule.map_subtype_le W U⟩⟩
        left_inv := fun ⟨U, hU⟩ ↦ Subtype.ext (Submodule.map_comap_eq_self
          (by simpa [Submodule.range_subtype] using (Finset.mem_filter.1 hU).2))
        right_inv := fun ⟨U, _⟩ ↦ Subtype.ext (Submodule.comap_map_eq_of_injective
          W.injective_subtype U) }
    have hcard : (s.filter fun U ↦ U ≤ W).card =
        gaussianBinomial (Fintype.card (ResidueField R)) (finrank (ResidueField R) W) j := by
      have h1 : (s.filter fun U ↦ U ≤ W).card =
          Nat.card {U : Submodule (ResidueField R) (Fin d → ResidueField R) //
            U ∈ s.filter (· ≤ W)} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [h1, Nat.card_congr e, TauCeti.card_submodule_finrank_eq_gaussianBinomial]
    rw [hcard]
    exact map_gaussianBinomial (Nat.castRingHom A) _ _ _
  -- Evaluate both inner sums using `transpose_inv_mul_mem_range_iff` and `mul_inv_mem_range_iff`.
  have hL_sum (j : Fin (m + 1)) :
      ∑ U ∈ s_m j, intMat.indicator (fun _ ↦ (1 : A))
        ((((GeneralLinearGroup.transposeMulEquiv (Fin m) (γ_m U)).unop⁻¹ : GL (Fin m) K) :
          Matrix (Fin m) (Fin m) K) * M) = gaussianBinomial q (m - r) j := by
    have hker_left : finrank (ResidueField R) (LinearMap.ker Mbarᵀ.mulVecLin) = m - r := by
      have h := LinearMap.finrank_range_add_finrank_ker Mbarᵀ.mulVecLin
      rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at h
      have hrank : finrank (ResidueField R) (LinearMap.range Mbarᵀ.mulVecLin) = r := by
        have ht := Matrix.rank_transpose Mbar
        rw [Matrix.rank, Matrix.rank, Matrix.cRank, Matrix.cRank] at ht
        have h1 : LinearMap.range Mbarᵀ.mulVecLin =
            Submodule.span (ResidueField R) (Set.range Mbarᵀ.col) := Matrix.range_mulVecLin Mbarᵀ
        have h2 : LinearMap.range Mbar.mulVecLin =
            Submodule.span (ResidueField R) (Set.range Mbar.col) := Matrix.range_mulVecLin Mbar
        dsimp only [r]
        rw [Module.finrank, Module.finrank, h1, h2]
        exact ht
      omega
    calc ∑ U ∈ s_m j, intMat.indicator (fun _ ↦ (1 : A))
            ((((GeneralLinearGroup.transposeMulEquiv (Fin m) (γ_m U)).unop⁻¹ : GL (Fin m) K) :
              Matrix (Fin m) (Fin m) K) * M)
        = ∑ U ∈ s_m j, if U ≤ LinearMap.ker Mbarᵀ.mulVecLin then (1 : A) else 0 := by
          refine Finset.sum_congr rfl fun U hU ↦ ?_
          obtain ⟨C, D, hC, hCD, hkerC⟩ := hγ_m j U hU
          simp only [Set.indicator, intMat, Set.mem_ofPred_eq, hM_map,
            transpose_inv_mul_mem_range_iff hϖ hπ hC hCD M₀, hkerC, Mbar]
      _ = (((s_m j).filter fun U ↦ U ≤ LinearMap.ker Mbarᵀ.mulVecLin).card : A) := by
          rw [Finset.sum_boole]
      _ = gaussianBinomial q (m - r) j := by
          rw [hcard_le m _ j (s_m j) (hs_m j), hker_left]
  have hR_sum (i : Fin (n + 1)) :
      ∑ V ∈ s_n i, intMat.indicator (fun _ ↦ (1 : A))
        (M * (((γ_n V)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) =
        gaussianBinomial q (n - r) i := by
    have hker_right : finrank (ResidueField R) (LinearMap.ker Mbar.mulVecLin) = n - r := by
      have h := LinearMap.finrank_range_add_finrank_ker Mbar.mulVecLin
      rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at h
      omega
    calc ∑ V ∈ s_n i, intMat.indicator (fun _ ↦ (1 : A))
            (M * (((γ_n V)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K))
        = ∑ V ∈ s_n i, if V ≤ LinearMap.ker Mbar.mulVecLin then (1 : A) else 0 := by
          refine Finset.sum_congr rfl fun V hV ↦ ?_
          obtain ⟨C, D, hC, hCD, hkerC⟩ := hγ_n i V hV
          simp only [Set.indicator, intMat, Set.mem_ofPred_eq, hM_map,
            mul_inv_mem_range_iff hϖ hπ hC hCD M₀, hkerC, Mbar]
      _ = (((s_n i).filter fun V ↦ V ≤ LinearMap.ker Mbar.mulVecLin).card : A) := by
          rw [Finset.sum_boole]
      _ = gaussianBinomial q (n - r) i := by
          rw [hcard_le n _ i (s_n i) (hs_n i), hker_right]
  -- Apply the `q`-binomial theorem to both sides and conclude by `qPochhammer_add`.
  have hqbinom (N d : ℕ) (hd : d ≤ N) (Z : A) :
      (∑ j : Fin (N + 1), (-Z) ^ (j : ℕ) * q ^ ((j : ℕ) * ((j : ℕ) - 1) / 2) *
        gaussianBinomial q d j) = qPochhammer Z q d := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (-Z) ^ j * q ^ (j * (j - 1) / 2) *
        gaussianBinomial q d j)]
    have hsplit :
        ∑ j ∈ range (N + 1), (-Z) ^ j * q ^ (j * (j - 1) / 2) * gaussianBinomial q d j =
          ∑ j ∈ range (d + 1), (-Z) ^ j * q ^ (j * (j - 1) / 2) * gaussianBinomial q d j := by
      refine (Finset.sum_subset (range_mono (Nat.succ_le_succ hd)) fun j _ hj ↦ ?_).symm
      rw [mem_range, not_lt] at hj
      rw [gaussianBinomial_eq_zero_of_lt q hj, mul_zero]
    rw [hsplit]
    have hprod := prod_one_add_pow_mul_eq_sum_gaussianBinomial q (-Z) d
    rw [qPochhammer_def]
    calc ∑ j ∈ range (d + 1), (-Z) ^ j * q ^ (j * (j - 1) / 2) * gaussianBinomial q d j
        = ∑ j ∈ range (d + 1), q ^ j.choose 2 * gaussianBinomial q d j * (-Z) ^ j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Nat.choose_two_right]; ring
      _ = ∏ i ∈ range d, (1 + q ^ i * -Z) := hprod.symm
      _ = ∏ i ∈ range d, (1 - Z * q ^ i) := Finset.prod_congr rfl fun _ _ ↦ by ring
  have hr_le_n : r ≤ n := by
    have := LinearMap.finrank_range_le Mbar.mulVecLin
    simpa [r, finrank_fintype_fun_eq_card] using this
  simp_rw [hL_sum, hR_sum]
  rw [hqbinom m (m - r) (Nat.sub_le m r) X, hqbinom n (n - r) (Nat.sub_le n r) (q ^ k * X),
    mul_comm (q ^ k) X, ← qPochhammer_add X q k (n - r)]
  congr 1
  omega

end HeckeRing.GLn
