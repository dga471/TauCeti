/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.FiniteProduct

/-!
# Conjugation scaling of additive Haar measure on self-adjoint matrices

Let `A` be a locally compact Hausdorff commutative topological star ring in which `2` is a unit
and some unit `j` satisfies `star j = -j`, and let `n` be a finite index type. An invertible
matrix `a ∈ GL_n(A)` acts on the self-adjoint matrices `selfAdjoint (Matrix n n A)` by
congruence `b ↦ a b aᴴ`.

Using `j` and `2⁻¹`, the space `Matrix n n A` decomposes as the product of two copies of
`selfAdjoint (Matrix n n A)` via `(p, q) ↦ 2⁻¹ • (j⁻¹ • q + p)`, and this additive
homeomorphism intertwines the diagonal congruence action with congruence on `Matrix n n A`.
Left multiplication by `a` on `Matrix n n A` scales additive Haar measure by
`(distribHaarChar (n → A) a) ^ #n`, and conjugate transpose intertwines right multiplication by
`aᴴ` with left multiplication by `a`, so congruence on `Matrix n n A` scales Haar measure by
`((distribHaarChar (n → A) a) ^ #n) ^ 2`. Taking square roots in `ℝ≥0` shows that congruence on
`selfAdjoint (Matrix n n A)` scales any regular additive Haar measure by
`(distribHaarChar (n → A) a) ^ #n`.

## Main results

* `MeasureTheory.conjugate_mem_selfAdjoint`: congruence `a * b * aᴴ` preserves self-adjoint
  matrices.
* `MeasureTheory.Measure.map_conjugate_selfAdjoint_matrix`: pushing a regular additive Haar
  measure on `selfAdjoint (Matrix n n A)` forward along `b ↦ a b aᴴ` scales it by
  `((distribHaarChar (n → A) a) ^ #n)⁻¹`.
* `MeasureTheory.integral_comp_conjugate_selfAdjoint_matrix`: the corresponding change of
  variables for Bochner integrals on `selfAdjoint (Matrix n n A)`.

## Provenance

Generalises the conjugation-scaling argument of `New.Exchange.map_conjugate_selfAdjoint` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of [ShortProof]
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), from `1 × 1` adelic matrices to `n × n` matrices
over a locally compact commutative star ring via `MeasureTheory.distribHaarChar`.
-/

public noncomputable section

open Matrix MeasureTheory Measure
open scoped NNReal

namespace MeasureTheory

/-- Congruence `a * b * aᴴ` preserves the self-adjoint matrices `selfAdjoint (Matrix n n A)`. -/
theorem conjugate_mem_selfAdjoint {A n : Type*} [CommRing A] [StarRing A] [Fintype n]
    (a : Matrix n n A) (b : selfAdjoint (Matrix n n A)) :
    a * b.val * aᴴ ∈ selfAdjoint (Matrix n n A) := by
  change (a * b.val * aᴴ)ᴴ = a * b.val * aᴴ
  have hb : b.valᴴ = b.val := b.property
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hb, Matrix.mul_assoc]

/-- The additive homeomorphism `selfAdjoint (Matrix n n A) × selfAdjoint (Matrix n n A) ≃ₜ+
Matrix n n A` built from an invertible `2` and a purely imaginary unit `j`. -/
private def selfAdjointProdEquiv {A n : Type*} [CommRing A] [StarRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [ContinuousStar A] (u2 : Aˣ) (hu2 : (u2 : A) = 2) (j : Aˣ)
    (hj : star (j : A) = -(j : A)) :
    selfAdjoint (Matrix n n A) × selfAdjoint (Matrix n n A) ≃ₜ+ Matrix n n A where
  toFun p := ((u2⁻¹ : Aˣ) : A) • (((j⁻¹ : Aˣ) : A) • (p.2 : Matrix n n A) + (p.1 : Matrix n n A))
  invFun M :=
    (⟨M + Mᴴ, by
        change (M + Mᴴ)ᴴ = M + Mᴴ
        simp [add_comm]⟩,
     ⟨(j : A) • M + ((j : A) • M)ᴴ, by
        change ((j : A) • M + ((j : A) • M)ᴴ)ᴴ = (j : A) • M + ((j : A) • M)ᴴ
        simp [add_comm]⟩)
  left_inv p := by
    have hu2_star : star ((u2⁻¹ : Aˣ) : A) = ((u2⁻¹ : Aˣ) : A) := by
      have h2 : star (u2 : A) = (u2 : A) := by rw [hu2, star_ofNat]
      calc star ((u2⁻¹ : Aˣ) : A)
          = star ((u2⁻¹ : Aˣ) : A) * ((u2 : A) * ((u2⁻¹ : Aˣ) : A)) := by simp
        _ = (star ((u2⁻¹ : Aˣ) : A) * star (u2 : A)) * ((u2⁻¹ : Aˣ) : A) := by rw [h2, mul_assoc]
        _ = star ((u2 : A) * ((u2⁻¹ : Aˣ) : A)) * ((u2⁻¹ : Aˣ) : A) := by rw [star_mul]
        _ = ((u2⁻¹ : Aˣ) : A) := by simp
    have hj_inv : star ((j⁻¹ : Aˣ) : A) = -((j⁻¹ : Aˣ) : A) := by
      calc star ((j⁻¹ : Aˣ) : A)
          = star ((j⁻¹ : Aˣ) : A) * ((j : A) * ((j⁻¹ : Aˣ) : A)) := by simp
        _ = -(star ((j⁻¹ : Aˣ) : A) * star (j : A)) * ((j⁻¹ : Aˣ) : A) := by
            rw [hj, mul_neg, neg_neg, mul_assoc]
        _ = -star ((j : A) * ((j⁻¹ : Aˣ) : A)) * ((j⁻¹ : Aˣ) : A) := by rw [star_mul]
        _ = -((j⁻¹ : Aˣ) : A) := by simp
    have hp1 : (p.1 : Matrix n n A)ᴴ = (p.1 : Matrix n n A) := p.1.property
    have hp2 : (p.2 : Matrix n n A)ᴴ = (p.2 : Matrix n n A) := p.2.property
    apply Prod.ext <;> apply Subtype.ext
    · change ((u2⁻¹ : Aˣ) : A) •
          (((j⁻¹ : Aˣ) : A) • (p.2 : Matrix n n A) + (p.1 : Matrix n n A)) +
          (((u2⁻¹ : Aˣ) : A) •
            (((j⁻¹ : Aˣ) : A) • (p.2 : Matrix n n A) + (p.1 : Matrix n n A)))ᴴ =
        (p.1 : Matrix n n A)
      simp only [conjTranspose_smul, conjTranspose_add, hu2_star, hj_inv, hp1, hp2, neg_smul,
        smul_add, smul_neg]
      rw [add_add_add_comm, add_neg_cancel, zero_add, ← two_smul A, smul_smul, ← hu2,
        Units.mul_inv, one_smul]
    · change (j : A) • (((u2⁻¹ : Aˣ) : A) •
            (((j⁻¹ : Aˣ) : A) • (p.2 : Matrix n n A) + (p.1 : Matrix n n A))) +
          ((j : A) • (((u2⁻¹ : Aˣ) : A) •
            (((j⁻¹ : Aˣ) : A) • (p.2 : Matrix n n A) + (p.1 : Matrix n n A))))ᴴ =
        (p.2 : Matrix n n A)
      simp only [conjTranspose_smul, conjTranspose_add, hp1, hp2, smul_add, smul_smul]
      rw [mul_left_comm (j : A) ((u2⁻¹ : Aˣ) : A) ((j⁻¹ : Aˣ) : A), Units.mul_inv, mul_one,
        star_mul, hu2_star, hj, mul_neg, neg_smul, add_add_add_comm,
        mul_comm ((u2⁻¹ : Aˣ) : A) (j : A), add_neg_cancel, add_zero,
        ← two_smul A, smul_smul, ← hu2, Units.mul_inv, one_smul]
  right_inv M := by
    simp only [conjTranspose_smul, hj, neg_smul, smul_add, smul_neg, smul_smul, Units.inv_mul,
      one_smul]
    rw [add_add_add_comm, neg_add_cancel, add_zero, ← two_smul A, smul_smul, ← hu2, Units.mul_inv,
      one_smul]
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, smul_add]
    abel
  continuous_toFun := by
    have h1 : Continuous fun p : selfAdjoint (Matrix n n A) × selfAdjoint (Matrix n n A) ↦
        ((j⁻¹ : Aˣ) : A) • (p.2 : Matrix n n A) :=
      (continuous_const_smul ((j⁻¹ : Aˣ) : A)).comp (continuous_subtypeVal.comp continuous_snd)
    have h2 : Continuous fun p : selfAdjoint (Matrix n n A) × selfAdjoint (Matrix n n A) ↦
        (p.1 : Matrix n n A) := continuous_subtypeVal.comp continuous_fst
    exact (continuous_const_smul ((u2⁻¹ : Aˣ) : A)).comp (h1.add h2)
  continuous_invFun := Continuous.prodMk
    (Continuous.subtype_mk (continuous_id.add continuous_star) _)
    (Continuous.subtype_mk
      ((continuous_const_smul (j : A)).add (continuous_const_smul (j : A)).star) _)

section SelfAdjointMatrix

variable {A n : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [ContinuousStar A] [LocallyCompactSpace A] [T2Space A] [SecondCountableTopology A]
  [Fintype n] [DecidableEq n]

/-- Congruence `(g, h) • M = g M hᴴ` as a distributive action of `GL n A × GL n A` on
`Matrix n n A`. -/
@[instance_reducible]
private def matrixCongruenceAction : DistribMulAction (GL n A × GL n A) (Matrix n n A) where
  smul p M := (p.1 : Matrix n n A) * M * (p.2 : Matrix n n A)ᴴ
  one_smul M := by
    change (1 : Matrix n n A) * M * (1 : Matrix n n A)ᴴ = M
    simp
  mul_smul p q M := by
    change ((p.1 * q.1 : GL n A) : Matrix n n A) * M * ((p.2 * q.2 : GL n A) : Matrix n n A)ᴴ =
      (p.1 : Matrix n n A) * ((q.1 : Matrix n n A) * M * (q.2 : Matrix n n A)ᴴ) *
        (p.2 : Matrix n n A)ᴴ
    simp [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc]
  smul_zero p := by
    change (p.1 : Matrix n n A) * 0 * (p.2 : Matrix n n A)ᴴ = 0
    simp
  smul_add p M N := by
    change (p.1 : Matrix n n A) * (M + N) * (p.2 : Matrix n n A)ᴴ =
      (p.1 : Matrix n n A) * M * (p.2 : Matrix n n A)ᴴ +
        (p.1 : Matrix n n A) * N * (p.2 : Matrix n n A)ᴴ
    simp [Matrix.mul_add, Matrix.add_mul]

/-- Congruence `a • b = a b aᴴ` as a distributive action of `GL n A` on
`selfAdjoint (Matrix n n A)`. -/
@[instance_reducible]
private def selfAdjointCongruenceAction :
    DistribMulAction (GL n A) (selfAdjoint (Matrix n n A)) where
  smul a b := ⟨(a : Matrix n n A) * b.val * (a : Matrix n n A)ᴴ,
    conjugate_mem_selfAdjoint (a : Matrix n n A) b⟩
  one_smul b := Subtype.ext (by
    change (1 : Matrix n n A) * b.val * (1 : Matrix n n A)ᴴ = b.val
    simp)
  mul_smul a₁ a₂ b := Subtype.ext (by
    change ((a₁ * a₂ : GL n A) : Matrix n n A) * b.val * ((a₁ * a₂ : GL n A) : Matrix n n A)ᴴ =
      (a₁ : Matrix n n A) * ((a₂ : Matrix n n A) * b.val * (a₂ : Matrix n n A)ᴴ) *
        (a₁ : Matrix n n A)ᴴ
    simp [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc])
  smul_zero a := Subtype.ext (by
    change (a : Matrix n n A) * 0 * (a : Matrix n n A)ᴴ = 0
    simp)
  smul_add a b₁ b₂ := Subtype.ext (by
    change (a : Matrix n n A) * (b₁.val + b₂.val) * (a : Matrix n n A)ᴴ =
      (a : Matrix n n A) * b₁.val * (a : Matrix n n A)ᴴ +
        (a : Matrix n n A) * b₂.val * (a : Matrix n n A)ᴴ
    simp [Matrix.mul_add, Matrix.add_mul])

omit [IsTopologicalRing A] [LocallyCompactSpace A] [SecondCountableTopology A]
  [Fintype n] [DecidableEq n] in
private lemma isClosed_selfAdjoint_matrix :
    IsClosed (selfAdjoint (Matrix n n A) : Set (Matrix n n A)) :=
  isClosed_eq continuous_star continuous_id

/-- The congruence action of `GL n A` on `selfAdjoint (Matrix n n A)` has Haar character
`(distribHaarChar (n → A) a) ^ #n`. -/
private theorem distribHaarChar_selfAdjoint_conjugate [ContinuousConstSMul (GL n A) (n → A)]
    (u2 : Aˣ) (hu2 : (u2 : A) = 2) (j : Aˣ) (hj : star (j : A) = -(j : A)) (a : GL n A) :
    let : LocallyCompactSpace (Matrix n n A) := Pi.locallyCompactSpace_of_finite
    let : LocallyCompactSpace (selfAdjoint (Matrix n n A)) :=
      isClosed_selfAdjoint_matrix.locallyCompactSpace
    let : DistribMulAction (GL n A) (selfAdjoint (Matrix n n A)) := selfAdjointCongruenceAction
    let : ContinuousConstSMul (GL n A) (selfAdjoint (Matrix n n A)) :=
      ⟨fun _ ↦ Continuous.subtype_mk
        ((continuous_const.mul continuous_subtypeVal).mul continuous_const) _⟩
    distribHaarChar (selfAdjoint (Matrix n n A)) a =
      distribHaarChar (n → A) a ^ Fintype.card n := by
  have : LocallyCompactSpace (Matrix n n A) := Pi.locallyCompactSpace_of_finite
  have : SecondCountableTopology (Matrix n n A) :=
    inferInstanceAs (SecondCountableTopology (n → n → A))
  have : LocallyCompactSpace (selfAdjoint (Matrix n n A)) :=
    isClosed_selfAdjoint_matrix.locallyCompactSpace
  have : SecondCountableTopology (selfAdjoint (Matrix n n A)) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : DistribMulAction (GL n A) (selfAdjoint (Matrix n n A)) := selfAdjointCongruenceAction
  let : ContinuousConstSMul (GL n A) (selfAdjoint (Matrix n n A)) :=
    ⟨fun g ↦ Continuous.subtype_mk
      ((continuous_const.mul continuous_subtypeVal).mul continuous_const) _⟩
  let : DistribMulAction (GL n A × GL n A) (Matrix n n A) := matrixCongruenceAction
  let : ContinuousConstSMul (GL n A × GL n A) (Matrix n n A) :=
    ⟨fun p ↦ (continuous_const.mul continuous_id).mul continuous_const⟩
  -- Left multiplication by `a` acts columnwise on `Matrix n n A ≃ₜ+ (n → n → A)`.
  let cols : Matrix n n A ≃ₜ+ (n → n → A) :=
    { toFun := fun M j i ↦ M i j
      invFun := fun f i j ↦ f j i
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      continuous_toFun := continuous_pi fun j ↦ continuous_pi fun i ↦
        (continuous_apply j).comp (continuous_apply i)
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply i).comp (continuous_apply j) }
  have hleft : distribHaarChar (Matrix n n A) (a, (1 : GL n A)) =
      distribHaarChar (n → A) a ^ Fintype.card n := by
    have hcols : ∀ M : Matrix n n A, cols ((a, (1 : GL n A)) • M) = a • cols M := fun M ↦ by
      ext k i
      change ((a : Matrix n n A) * M * (1 : Matrix n n A)ᴴ) i k =
        ((a : Matrix n n A) *ᵥ fun r ↦ M r k) i
      rw [conjTranspose_one, Matrix.mul_one]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [cols.distribHaarChar_eq (a, (1 : GL n A)) a hcols, distribHaarChar_pi, Finset.prod_const,
      Finset.card_univ]
  -- Conjugate transpose intertwines right multiplication by `aᴴ` with left multiplication by `a`.
  let starEquiv : Matrix n n A ≃ₜ+ Matrix n n A :=
    ContinuousAddEquiv.mk starAddEquiv continuous_star continuous_star
  have hright : distribHaarChar (Matrix n n A) ((1 : GL n A), a) =
      distribHaarChar (Matrix n n A) (a, (1 : GL n A)) :=
    starEquiv.distribHaarChar_eq ((1 : GL n A), a) (a, (1 : GL n A)) fun M ↦ by
      change ((1 : Matrix n n A) * M * (a : Matrix n n A)ᴴ)ᴴ =
        (a : Matrix n n A) * Mᴴ * (1 : Matrix n n A)ᴴ
      simp
  -- Decompose `Matrix n n A` into two copies of `selfAdjoint (Matrix n n A)`.
  let e := selfAdjointProdEquiv (n := n) u2 hu2 j hj
  have he : ∀ p : selfAdjoint (Matrix n n A) × selfAdjoint (Matrix n n A),
      e (a • p) = (a, a) • e p := fun p ↦ by
    simp only [e, selfAdjointProdEquiv, ContinuousAddEquiv.coe_mk, AddEquiv.coe_mk,
      Equiv.coe_fn_mk]
    change ((u2⁻¹ : Aˣ) : A) • (((j⁻¹ : Aˣ) : A) • ((a : Matrix n n A) * (p.2 : Matrix n n A) *
          (a : Matrix n n A)ᴴ) + (a : Matrix n n A) * (p.1 : Matrix n n A) *
          (a : Matrix n n A)ᴴ) =
      (a : Matrix n n A) * (((u2⁻¹ : Aˣ) : A) • (((j⁻¹ : Aˣ) : A) • (p.2 : Matrix n n A) +
          (p.1 : Matrix n n A))) * (a : Matrix n n A)ᴴ
    simp [Matrix.mul_add, Matrix.add_mul]
  have hsq : distribHaarChar (selfAdjoint (Matrix n n A)) a ^ 2 =
      (distribHaarChar (n → A) a ^ Fintype.card n) ^ 2 := by
    have hprod : ((a, a) : GL n A × GL n A) = (a, 1) * (1, a) := by ext <;> simp
    rw [sq, ← distribHaarChar_prod, e.distribHaarChar_eq a (a, a) he, hprod, map_mul, hright,
      hleft, sq]
  exact (pow_left_inj₀ zero_le zero_le two_ne_zero).mp hsq

/-- Pushing a regular additive Haar measure on `selfAdjoint (Matrix n n A)` forward along
congruence `b ↦ a b aᴴ` divides it by `(distribHaarChar (n → A) a) ^ #n`. -/
theorem Measure.map_conjugate_selfAdjoint_matrix [MeasurableSpace A] [BorelSpace A]
    [ContinuousConstSMul (GL n A) (n → A)]
    (μ : Measure (selfAdjoint (Matrix n n A))) [μ.IsAddHaarMeasure] [μ.Regular]
    (h2 : IsUnit (2 : A)) (hj : ∃ j : Aˣ, star (j : A) = -(j : A)) (a : GL n A) :
    μ.map (fun b : selfAdjoint (Matrix n n A) ↦
        (⟨(a : Matrix n n A) * b.val * (a : Matrix n n A)ᴴ,
          conjugate_mem_selfAdjoint (a : Matrix n n A) b⟩ :
          selfAdjoint (Matrix n n A))) =
      ((distribHaarChar (n → A) a ^ Fintype.card n)⁻¹) • μ := by
  obtain ⟨u2, hu2⟩ := h2
  obtain ⟨j, hj⟩ := hj
  have : LocallyCompactSpace (Matrix n n A) := Pi.locallyCompactSpace_of_finite
  have : SecondCountableTopology (Matrix n n A) :=
    inferInstanceAs (SecondCountableTopology (n → n → A))
  have : LocallyCompactSpace (selfAdjoint (Matrix n n A)) :=
    isClosed_selfAdjoint_matrix.locallyCompactSpace
  have : SecondCountableTopology (selfAdjoint (Matrix n n A)) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : DistribMulAction (GL n A) (selfAdjoint (Matrix n n A)) := selfAdjointCongruenceAction
  let : ContinuousConstSMul (GL n A) (selfAdjoint (Matrix n n A)) :=
    ⟨fun g ↦ Continuous.subtype_mk
      ((continuous_const.mul continuous_subtypeVal).mul continuous_const) _⟩
  rw [← distribHaarChar_selfAdjoint_conjugate u2 hu2 j hj a]
  exact map_smul_eq_inv_distribHaarChar_smul μ a

/-- Change of variables for Bochner integrals on `selfAdjoint (Matrix n n A)` along congruence
`b ↦ a b aᴴ`. -/
theorem integral_comp_conjugate_selfAdjoint_matrix [MeasurableSpace A] [BorelSpace A]
    [ContinuousConstSMul (GL n A) (n → A)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure (selfAdjoint (Matrix n n A))) [μ.IsAddHaarMeasure] [μ.Regular]
    (h2 : IsUnit (2 : A)) (hj : ∃ j : Aˣ, star (j : A) = -(j : A)) (a : GL n A)
    (f : selfAdjoint (Matrix n n A) → F) :
    ∫ b, f ⟨(a : Matrix n n A) * b.val * (a : Matrix n n A)ᴴ,
        conjugate_mem_selfAdjoint (a : Matrix n n A) b⟩ ∂μ =
      (((distribHaarChar (n → A) a ^ Fintype.card n : ℝ≥0) : ℝ)⁻¹) • ∫ b, f b ∂μ := by
  obtain ⟨u2, hu2⟩ := h2
  obtain ⟨j, hj⟩ := hj
  have : LocallyCompactSpace (Matrix n n A) := Pi.locallyCompactSpace_of_finite
  have : SecondCountableTopology (Matrix n n A) :=
    inferInstanceAs (SecondCountableTopology (n → n → A))
  have : LocallyCompactSpace (selfAdjoint (Matrix n n A)) :=
    isClosed_selfAdjoint_matrix.locallyCompactSpace
  have : SecondCountableTopology (selfAdjoint (Matrix n n A)) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : DistribMulAction (GL n A) (selfAdjoint (Matrix n n A)) := selfAdjointCongruenceAction
  let : ContinuousConstSMul (GL n A) (selfAdjoint (Matrix n n A)) :=
    ⟨fun g ↦ Continuous.subtype_mk
      ((continuous_const.mul continuous_subtypeVal).mul continuous_const) _⟩
  rw [← distribHaarChar_selfAdjoint_conjugate u2 hu2 j hj a]
  exact integral_comp_smul_eq_inv_distribHaarChar_smul μ f a

end SelfAdjointMatrix

end MeasureTheory
