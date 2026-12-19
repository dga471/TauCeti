/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix
import TauCeti.Algebra.Group.AddChar.Quotient
import TauCeti.Analysis.Fourier.CompactAbelian

/-!
# Fourier uniqueness on the additive quotient of adelic matrices

Let `K` be a number field and `m`, `n` finite index types. A continuous function `F` on
`M_{m × n}(K_∞) × M_{m × n}(𝔸_f)` that is periodic under the rational matrices `M_{m × n}(K)`
and whose Fourier coefficients against every trace character
`b ↦ ψ (tr (R b))` (`R ∈ M_{n × m}(K)`) vanish is identically zero
(`TauCeti.GlobalNumberFields.eq_zero_of_forall_quotientMean_adeleAddChar_mul_eq_zero`).

This combines the compact-abelian uniqueness criterion
`AddChar.eq_zero_of_forall_integral_addChar_smul_eq_zero` with the self-duality of
rational matrices under the trace pairing
(`TauCeti.GlobalNumberFields.forall_adeleAddChar_trace_map_mul_eq_one_iff`).

## Main results

* `TauCeti.GlobalNumberFields.adeleMatrixProdQuotientChar`: the trace character of the product
  matrix quotient `(M_{m × n}(K_∞) × M_{m × n}(𝔸_f)) ⧸ M_{m × n}(K)` labelled by `R ∈ M_{n × m}(K)`.
* `TauCeti.GlobalNumberFields.eq_zero_of_forall_quotientMean_adeleAddChar_mul_eq_zero`: a
  continuous periodic function on `M_{m × n}(K_∞) × M_{m × n}(𝔸_f)` whose trace-character
  quotient means all vanish is zero.

## Provenance

Adapts `New.IsDualFamily.eq_zero_of_quotMean_mul_eq_zero` (with `New.isDualFamily_ratMatrices`) in
`src/Lib/Adelic/Adeles/StrongApproximation.lean` of [ShortProof]
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), using
`AddChar.eq_zero_of_forall_integral_addChar_smul_eq_zero` and `AddSubgroup.quotientMean`.
-/

public noncomputable section

open MeasureTheory Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K m n : Type*} [Field K] [NumberField K] [Fintype m] [Fintype n]

/-- The trace character of `(M_{m × n}(K_∞) × M_{m × n}(𝔸_f)) ⧸ M_{m × n}(K)` induced by
`b ↦ ψ (tr (R b_∞), tr (R b_f))`. -/
def adeleMatrixProdQuotientChar (R : Matrix n m K) :
    AddChar ((Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) ⧸
      principalMatrixProdSubgroup K m n) Circle :=
  let L : (Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) →+ 𝔸[K] :=
    { toFun := fun b ↦ ((R.map (algebraMap K _) * b.1).trace, (R.map (algebraMap K _) * b.2).trace)
      map_zero' := by
        simp only [Prod.fst_zero, Prod.snd_zero, Matrix.mul_zero, Matrix.trace_zero]
        rfl
      map_add' := fun a b ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.trace_add]
        rfl }
  ((adeleAddChar K).compAddMonoidHom L).quotientLift _ fun b hb ↦ by
    obtain ⟨q, rfl⟩ := (mem_principalMatrixProdSubgroup K).mp hb
    have h1 : (R.map (algebraMap K (InfiniteAdeleRing K)) *
        q.map (algebraMap K (InfiniteAdeleRing K))).trace =
        algebraMap K (InfiniteAdeleRing K) (R * q).trace := by
      rw [← Matrix.map_mul, ← AddMonoidHom.map_trace]
    have h2 : (R.map (algebraMap K 𝔸ᶠ[K]) * q.map (algebraMap K 𝔸ᶠ[K])).trace =
        algebraMap K 𝔸ᶠ[K] (R * q).trace := by
      rw [← Matrix.map_mul, ← AddMonoidHom.map_trace]
    have hL : L (q.map (algebraMap K _), q.map (algebraMap K _)) =
        algebraMap K 𝔸[K] (R * q).trace :=
      Prod.ext h1 h2
    rw [AddChar.compAddMonoidHom_apply, hL, adeleAddChar_algebraMap]

@[simp]
theorem adeleMatrixProdQuotientChar_mk (R : Matrix n m K)
    (b : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) :
    adeleMatrixProdQuotientChar R
        (b : (Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) ⧸
          principalMatrixProdSubgroup K m n) =
      adeleAddChar K ((R.map (algebraMap K _) * b.1).trace,
        (R.map (algebraMap K _) * b.2).trace) := by
  rw [adeleMatrixProdQuotientChar, AddChar.quotientLift_mk]
  rfl

/-- **Fourier uniqueness on the adelic matrix quotient**: a continuous function `F` on
`M_{m × n}(K_∞) × M_{m × n}(𝔸_f)` invariant under `M_{m × n}(K)` whose quotient means against all
rational trace characters `ψ (tr (R b))` vanish is identically zero. -/
theorem eq_zero_of_forall_quotientMean_adeleAddChar_mul_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K] → E}
    (hcont : Continuous F)
    (hper : ∀ b, ∀ q ∈ principalMatrixProdSubgroup K m n, F (b + q) = F b)
    (hmean : ∀ R : Matrix n m K,
      (principalMatrixProdSubgroup K m n).quotientMean (fun b ↦
        (adeleAddChar K ((R.map (algebraMap K _) * b.1).trace,
          (R.map (algebraMap K _) * b.2).trace) : ℂ) • F b) = 0) :
    F = 0 := by
  let : MeasurableSpace ((Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) ⧸
      principalMatrixProdSubgroup K m n) := borel _
  have : BorelSpace ((Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) ⧸
      principalMatrixProdSubgroup K m n) := ⟨rfl⟩
  let f : ((Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) ⧸
      principalMatrixProdSubgroup K m n) → E :=
    Quotient.lift F fun a b hab ↦ by
      simpa [add_comm] using (hper a _ (QuotientAddGroup.leftRel_apply.mp hab)).symm
  have hf_cont : Continuous f :=
    (continuous_coinduced_dom (f := fun b : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K] ↦
      (b : (Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) ⧸
        principalMatrixProdSubgroup K m n))).mpr hcont
  let χ : AddChar (Matrix n m K)
      (AddChar ((Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) ⧸
        principalMatrixProdSubgroup K m n) Circle) :=
    { toFun := adeleMatrixProdQuotientChar
      map_zero_eq_one' := by
        ext q
        induction q using QuotientAddGroup.induction_on with | H b =>
        simp only [adeleMatrixProdQuotientChar_mk, Matrix.map_zero _ (map_zero _), Matrix.zero_mul,
          Matrix.trace_zero, one_apply]
        exact congrArg Subtype.val (AddChar.map_zero_eq_one (adeleAddChar K))
      map_add_eq_mul' := fun R S ↦ by
        ext q
        induction q using QuotientAddGroup.induction_on with | H b =>
        simp only [adeleMatrixProdQuotientChar_mk, mul_apply, Matrix.map_add _ (map_add _),
          Matrix.add_mul, Matrix.trace_add]
        have hsum : (((R.map (algebraMap K _) * b.1).trace +
              (S.map (algebraMap K _) * b.1).trace,
            (R.map (algebraMap K _) * b.2).trace +
              (S.map (algebraMap K _) * b.2).trace) : 𝔸[K]) =
            ((R.map (algebraMap K _) * b.1).trace, (R.map (algebraMap K _) * b.2).trace) +
            ((S.map (algebraMap K _) * b.1).trace, (S.map (algebraMap K _) * b.2).trace) := rfl
        rw [hsum, AddChar.map_add_eq_mul] }
  have hχ_cont (R : Matrix n m K) : Continuous (χ R) := by
    refine (continuous_coinduced_dom (f := fun b : Matrix m n (InfiniteAdeleRing K) ×
      Matrix m n 𝔸ᶠ[K] ↦ (b : (Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) ⧸
        principalMatrixProdSubgroup K m n))).mpr ?_
    have heq : (⇑(χ R) ∘ fun b : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K] ↦
        (b : (Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) ⧸
          principalMatrixProdSubgroup K m n)) =
        fun b ↦ adeleAddChar K ((R.map (algebraMap K _) * b.1).trace,
          (R.map (algebraMap K _) * b.2).trace) :=
      funext fun b ↦ adeleMatrixProdQuotientChar_mk R b
    rw [heq]
    exact continuous_adeleAddChar.comp
      (((continuous_const.matrix_mul continuous_fst).matrix_trace).prodMk
        ((continuous_const.matrix_mul continuous_snd).matrix_trace))
  have hχ_sep : ∀ x, (∀ R : Matrix n m K, χ R x = 1) → x = 0 := by
    intro x hx
    induction x using QuotientAddGroup.induction_on with | H b =>
    rw [QuotientAddGroup.eq_zero_iff]
    let M : Matrix m n 𝔸[K] := Matrix.of fun i j ↦ (b.1 i j, b.2 i j)
    have hM : ∀ R : Matrix n m K, adeleAddChar K (R.map (algebraMap K 𝔸[K]) * M).trace = 1 := by
      intro R
      have htr : (R.map (algebraMap K 𝔸[K]) * M).trace =
          ((R.map (algebraMap K _) * b.1).trace, (R.map (algebraMap K _) * b.2).trace) := by
        refine Prod.ext ?_ ?_ <;>
          simp [M, Matrix.trace, Matrix.mul_apply, AdeleRing.algebraMap_fst_def,
            AdeleRing.algebraMap_snd_def]
      rw [htr, ← adeleMatrixProdQuotientChar_mk R b]
      exact hx R
    have hrat := (forall_adeleAddChar_trace_map_mul_eq_one_iff M).mp hM
    choose q hq using hrat
    refine (mem_principalMatrixProdSubgroup K).mpr ⟨Matrix.of q, Prod.ext ?_ ?_⟩
    · exact Matrix.ext fun i j ↦ congrArg (fun z : 𝔸[K] ↦ z.1) (hq i j)
    · exact Matrix.ext fun i j ↦ congrArg (fun z : 𝔸[K] ↦ z.2) (hq i j)
  have hf_zero : f = 0 :=
    AddChar.eq_zero_of_forall_integral_addChar_smul_eq_zero χ (Measure.addHaarMeasure ⊤) hχ_cont
      hχ_sep hf_cont fun R _ ↦ by
        have hlift := (principalMatrixProdSubgroup K m n).quotientMean_eq_integral_lift
          (Measure.addHaarMeasure ⊤)
          (F := fun b ↦ (adeleAddChar K ((R.map (algebraMap K _) * b.1).trace,
            (R.map (algebraMap K _) * b.2).trace) : ℂ) • F b)
          fun b q hq ↦ by
            have hq' : ((b + q : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) :
                (Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) ⧸
                  principalMatrixProdSubgroup K m n) = (b : _) :=
              QuotientAddGroup.mk_add_of_mem b hq
            have hχq := congrArg (fun z ↦ (adeleMatrixProdQuotientChar R z : ℂ)) hq'
            rw [adeleMatrixProdQuotientChar_mk, adeleMatrixProdQuotientChar_mk] at hχq
            rw [hχq, hper b q hq]
        rw [hmean R] at hlift
        refine Eq.trans ?_ hlift.symm
        congr 1 with q
        induction q using QuotientAddGroup.induction_on with | H b =>
        simp only [χ, AddChar.coe_mk, adeleMatrixProdQuotientChar_mk, f, Quotient.lift_mk]
  funext b
  exact congrFun hf_zero (b : _)

end TauCeti.GlobalNumberFields
