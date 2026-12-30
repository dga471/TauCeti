/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Ultra.TranslateOp
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.PadicModel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Basic

import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# A Hecke contraction on `p`-adic models of algebraic modular forms

Let `w` be a split finite place of a CM field `E` and `k : ℕ`. Read a coinduced function `f` of
weight `(μ', e')` `p`-adically through `j : ℂ →+* F`, and form its model
`F(g) = M ρ_{μ',e'}(g)⁻¹ j(f(g))` for a coordinate matrix `M`, where `ρ_{μ',e'}` is the `p`-adic
weight (`TauCeti.CMType.padicWeightRep`). The coset representatives `x` of the Hecke operator
`T_{w,n-k}` act on such models through the matrices `ρ_{μ,e}(x)`, whose entries are bounded;
dividing by an entry of largest norm gives an operator that does not increase sup norms and
multiplies the model of every `f` with Hecke polynomial `P` at `w` by `a · j(P.coeff k)`, whenever
`M` intertwines the two weights on `ι_w(GL_n(E_w))`. If `w` does not lie above `p`, the matrices
are `1` and `a = -1`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.padicComponents_ofSplitPlace_of_ne`: the component of `ι_w(g)`
  at an embedding is `1` unless the prime that the embedding induces is `w` or `conj w`.
* `TauCeti.CMType.padicWeightRep_ofSplitPlace_of_notMem`: the `p`-adic weight is trivial on
  `ι_w(GL_n(E_w))` if `w` does not lie above `p`.
* `TauCeti.CMType.exists_contraction_padicModel_hasSplitHeckePolynomialAt`: the Hecke contraction
  on `p`-adic models.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`New.padicComponents_ofSplitPlace` and `New.GaloisRep.exists_padicModel_hecke_contraction` in
`src/Lib/GaloisRep/WeightCongruence.lean`.
-/

public section

noncomputable section

open IsDedekindDomain Matrix NumberField Representation TauCeti.DualWeylModule
  HeckeRing.GLn
open scoped Pointwise

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  {T : Type*} (σ : T → E →+* F) {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)

/-- The component of `ι_w(g)` at `τ` is `1` if the prime that `σ τ` induces is neither `w` nor
`conj w`. -/
theorem padicComponents_ofSplitPlace_of_ne (g : GL ι (w.adicCompletion E)) {τ : T}
    (h₁ : (σ τ).padicPrime p ≠ w) (h₂ : (σ τ).padicPrime p ≠ w.conjPlace) :
    padicComponents p σ (ofSplitPlace E ι w hw g) τ = 1 := by
  ext a b
  have h := congrArg (fun x : GL ι (((σ τ).padicPrime p).adicCompletion E) ↦ x.val a b)
    (proj_ofSplitPlace_of_ne hw h₁ h₂ g)
  simp only [proj_apply] at h
  rw [padicComponents_apply, GeneralLinearGroup.map_apply, RingHom.finiteAdeleRingExtension_apply,
    h, Units.val_one, Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

end TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.CMType

open TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
  {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (j : ℂ →+* F)
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)

local notation "X" => FramedHermitianSpace.standard E (Fin n)

/-- If `w` does not lie above `p`, the `p`-adic weight is trivial on `ι_w(GL_n(E_w))`. -/
theorem padicWeightRep_ofSplitPlace_of_notMem (hp : (p : 𝓞 E) ∉ w.asIdeal)
    (g : GL (Fin n) (w.adicCompletion E)) :
    Φ.padicWeightRep μ e p j (ofSplitPlace E (Fin n) w hw g) = 1 := by
  have h : padicComponents p (fun τ ↦ j.comp (ComplexEmbedding.conjugate (Φ.embedding τ)))
      (ofSplitPlace E (Fin n) w hw g) = 1 := funext fun τ ↦ by
    -- the right side `(1 : T → GL _ F) τ` is `1` by definition
    have hmem := RingHom.natCast_p_mem_padicPrime
      (j.comp (ComplexEmbedding.conjugate (Φ.embedding τ))) p
    refine padicComponents_ofSplitPlace_of_ne p _ hw g (fun h ↦ hp (h ▸ hmem)) fun h ↦ hp ?_
    exact (HeightOneSpectrum.natCast_mem_asIdeal_conjPlace_iff w p).mp (h ▸ hmem)
  rw [padicWeightRep_apply, h, map_one]

/-- **Hecke contraction on `p`-adic models.** For a split place `w` and `k : ℕ` there are a scalar
`a ≠ 0`, equal to `-1` if `w` does not lie above `p`, and a linear operator `T` that does not
increase uniform bounds, such that for every weight `(μ', e')`, every coinduced function `f` of
that weight with Hecke polynomial `P` at `w`, and every `M` intertwining the `p`-adic weights
`(μ, e)` and `(μ', e')` on `ι_w(GL_n(E_w))`, `T` multiplies the model
`(g, i) ↦ (M ρ_{μ',e'}(g⁻¹) j(f(g)))_i` by `a * j (P.coeff k)`. -/
theorem exists_contraction_padicModel_hasSplitHeckePolynomialAt (k : ℕ) :
    ∃ a : F, a ≠ 0 ∧ ((p : 𝓞 E) ∉ w.asIdeal → a = -1) ∧
      ∃ T : Module.End F (finiteAdelicUnitaryGroup E (Fin n) × (∀ τ, BoundedSSYT n (μ τ)) → F),
        (∀ (φ : finiteAdelicUnitaryGroup E (Fin n) × (∀ τ, BoundedSSYT n (μ τ)) → F) (r : ℝ),
          (∀ z, ‖φ z‖ ≤ r) → ∀ z, ‖T φ z‖ ≤ r) ∧
        ∀ (μ' : InfinitePlace E → YoungDiagram) (e' : InfinitePlace E → ℤ)
          [∀ τ, DecidableEq (BoundedSSYT n (μ' τ))]
          (f : coindV (X).finiteRationalEmbedding ((X).coefficientRep (Φ.schurWeightRep n μ' e')))
          (P : Polynomial ℂ) (M : Matrix (∀ τ, BoundedSSYT n (μ τ)) (∀ τ, BoundedSSYT n (μ' τ)) F),
          (coind (X).finiteRationalEmbedding
            ((X).coefficientRep (Φ.schurWeightRep n μ' e'))).HasSplitHeckePolynomialAt w hw f P →
          (∀ g : GL (Fin n) (w.adicCompletion E),
            (Φ.padicWeightRep μ e p j (ofSplitPlace E (Fin n) w hw g)).val * M *
              (Φ.padicWeightRep μ' e' p j (ofSplitPlace E (Fin n) w hw g)⁻¹).val = M) →
          T (fun z ↦ (M *ᵥ ((Φ.padicWeightRep μ' e' p j z.1⁻¹).val *ᵥ
              Φ.padicValues μ' e' j f z.1)) z.2) =
            (a * j (P.coeff k)) • fun z ↦ (M *ᵥ ((Φ.padicWeightRep μ' e' p j z.1⁻¹).val *ᵥ
              Φ.padicValues μ' e' j f z.1)) z.2 := by
  classical
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
    (w.adicCompletionIntegers E) (w.adicCompletion E)
  let K₀ := integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)
  let Q := K₀ ⧸ (ConjAct.toConjAct (minusculeDiag π n (n - k)) • K₀).subgroupOf K₀
  have : Fintype Q := Fintype.ofFinite Q
  -- `x q` are the coset representatives of `T_{w,n-k}`, acting through `ρ_{μ,e}(x q)`.
  let x (q : Q) := ofSplitPlace E (Fin n) w hw ((q.out : GL (Fin n) _) * minusculeDiag π n (n - k))
  let A (q : Q) := (Φ.padicWeightRep μ e p j (x q)).val
  obtain ⟨a, ha, ha₁, hT⟩ :=
    exists_ultrametric_contraction_matrixTranslateOp Finset.univ (fun q g ↦ g * x q) A
  -- the integer factor of `P.coeff k` in terms of the eigenvalue of `T_{w,n-k}`
  let c : ℤ := if k ≤ n then (-1) ^ (n - k) * Nat.card (𝓞 E ⧸ w.asIdeal) ^ (n - k).choose 2 else 0
  refine ⟨a, ha, fun hp ↦ ha₁ fun q _ ↦ ?_, (c : F) • a • matrixTranslateOp Finset.univ
    (fun q g ↦ g * x q) A, fun φ r hφ z ↦ ?_, fun μ' e' _ f P M hP hM ↦ ?_⟩
  · dsimp only [A, x]
    rw [padicWeightRep_ofSplitPlace_of_notMem Φ μ e p j hw hp, Units.val_one]
  · rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one F _)).trans (hT φ r hφ z)
  obtain ⟨hsph, t, rfl, ht⟩ := hasSplitHeckePolynomialAt_iff.mp hP
  by_cases hk : k ≤ n
  swap
  · rw [coeff_glnHeckePolynomial_of_lt _ _ (not_le.mp hk)]
    simp [c, hk]
  have hkey : ∑ q, coind (X).finiteRationalEmbedding
      ((X).coefficientRep (Φ.schurWeightRep n μ' e')) (x q) f = t ⟨n - k, by omega⟩ • f := by
    rw [← finsum_eq_sum_of_fintype, ← splitHeckeOperator_apply_eq_finsum hw hϖ hπ _ hsph]
    -- `((⟨n - k, _⟩ : Fin (n + 1)) : ℕ)` is `n - k` by definition
    exact ht ⟨n - k, by omega⟩
  have hf (g : finiteAdelicUnitaryGroup E (Fin n)) : ∑ q, Φ.padicValues μ' e' j f (g * x q) =
      j (t ⟨n - k, by omega⟩) • Φ.padicValues μ' e' j f g := by
    ext i
    have h := congrArg (fun v : coindV (X).finiteRationalEmbedding
      ((X).coefficientRep (Φ.schurWeightRep n μ' e')) ↦
        j (WeylCoord.toCoords _ _ (v.val g) i)) hkey
    simpa [map_sum, Submodule.coe_sum, Finset.sum_apply, coe_coind_apply,
      WeylCoord.toCoords_apply] using h
  have hA (q : Q) (_ : q ∈ Finset.univ) (g : finiteAdelicUnitaryGroup E (Fin n)) :
      A q * M * (Φ.padicWeightRep μ' e' p j (g * x q)⁻¹).val =
        M * (Φ.padicWeightRep μ' e' p j g⁻¹).val := by
    rw [_root_.mul_inv_rev, map_mul, Units.val_mul, ← Matrix.mul_assoc, hM]
  have hcoeff := coeff_glnHeckePolynomial (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) t ⟨n - k, by omega⟩
  rw [Nat.sub_sub_self hk] at hcoeff
  rw [LinearMap.smul_apply, LinearMap.smul_apply, matrixTranslateOp_eq_smul_of_intertwine _ _ _ M
    (fun g ↦ (Φ.padicWeightRep μ' e' p j g⁻¹).val) _ _ hA hf, hcoeff]
  ext z
  simp [c, hk, mul_left_comm, mul_assoc]

end TauCeti.CMType
