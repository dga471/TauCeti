/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.HeckePolynomial

/-!
# Hecke polynomial transfer for theta lifts

Let `E` be a CM field with CM type `Φ` and Weil data `W`, containing primitive fourth and seventh
roots of unity, let `S` and `T` be framed hermitian spaces of ranks `n` and `m = n + k`, and let
`Θ` be a theta kernel for `(S, T)` whose representation is the pair Weil representation
`W.pairWeilRep s t a b h₄ h₇`.

At a split finite place `w` of `E` (`w.conjPlace ≠ w`) where `a` and `b` are unramified, with
uniformizer `ϖ` of `𝒪_w`, image `π` in `E_wˣ`, residue cardinality `q`, and Frobenius values
`α = W.frobeniusValue (normOneCharacterToCircle a) n w ⟨π, _⟩` and
`β = W.frobeniusValue (normOneCharacterToCircle b) m w ⟨π, _⟩`, this file applies the bilinear
Hecke transfer theorems of
`TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.HeckePolynomial`
to the theta lift `Θ.lift (S.rationalPoints.cutoffMeasure μ) f y`:

* `TauCeti.WeilData.splitHeckePolyEval_thetaLift_eq`: for `f` fixed by
  `W.projOn (pairSigns t s) {w}` and a measurable `Γ_S`-invariant rapid-decay function `y`
  spherical at `w`, `Θ.lift ν f y` is spherical at `w` and satisfies
  `P_w(X) (Θ.lift ν f y) = qPochhammer (α X) q k • Θ.lift ν f (P_w(q^k α β⁻¹ X) y)`.
* `TauCeti.WeilData.hasSplitHeckePolynomialAt_thetaLift`: if `y` has split Hecke polynomial `P_S`
  at `w`, then `Θ.lift ν f y` has split Hecke polynomial
  `(∏_{r=0}^{k-1} (X - q^r α)) * P_S.scaleRoots (q^k α β⁻¹)` at `w`.

## Main results

* `TauCeti.WeilData.rapidDecayAutomorphicSubmodule`, `TauCeti.WeilData.rapidDecayAutomorphicRep`,
  `TauCeti.WeilData.thetaLiftBilinear`: the `ℂ`-submodule of measurable `Γ_S`-invariant rapid-decay
  functions on `G(s)`, its right-translation representation of `G_f(s)`, and the equivariant
  bilinear theta-lift pairing.
* `TauCeti.WeilData.splitHeckePolyEval_thetaLift_eq`: operator transfer on theta lifts.
* `TauCeti.WeilData.hasSplitHeckePolynomialAt_thetaLift`: Hecke polynomial transfer on theta lifts.

## Attribution

Adapted from `New.heckeTransfer_thetaLift` in `grh/src/Lib/Weil/Unramified/HeckeTransfer.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField NumberField.IsCMField MeasureTheory Polynomial Finset TauCeti
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.finiteAdelicUnitaryGroup
open scoped NumberField NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-! ### Rapid-decay automorphic submodule and bilinear theta-lift pairing -/

/-- The `ℂ`-submodule of measurable, `Γ_S`-left-invariant, rapid-decay functions on `G(s)`. -/
def rapidDecayAutomorphicSubmodule {n : ℕ} {s : Fin n → ℤˣ}
    (S : FramedHermitianSpace E s) [MeasurableSpace (adelicUnitaryGroup E s)] :
    Submodule ℂ (adelicUnitaryGroup E s → ℂ) where
  carrier := {z | Measurable z ∧ S.HasRapidDecay z ∧
    ∀ γ ∈ S.rationalPoints, ∀ g, z (γ * g) = z g}
  add_mem' {z₁ z₂} hz₁ hz₂ :=
    ⟨hz₁.1.add hz₂.1, hz₁.2.1.add hz₂.2.1,
      fun γ hγ g ↦ by simp [hz₁.2.2 γ hγ g, hz₂.2.2 γ hγ g]⟩
  zero_mem' := ⟨measurable_const, S.hasRapidDecay_zero, fun _ _ _ ↦ rfl⟩
  smul_mem' c {z} hz :=
    ⟨hz.1.const_smul c, hz.2.1.const_smul c, fun γ hγ g ↦ by simp [hz.2.2 γ hγ g]⟩

/-- Membership criterion for `rapidDecayAutomorphicSubmodule`. -/
@[simp]
theorem mem_rapidDecayAutomorphicSubmodule_iff {n : ℕ} {s : Fin n → ℤˣ}
    (S : FramedHermitianSpace E s) [MeasurableSpace (adelicUnitaryGroup E s)]
    {z : adelicUnitaryGroup E s → ℂ} :
    z ∈ rapidDecayAutomorphicSubmodule S ↔
      Measurable z ∧ S.HasRapidDecay z ∧ ∀ γ ∈ S.rationalPoints, ∀ g, z (γ * g) = z g :=
  Iff.rfl

/-- Right translation by `finiteAdelicUnitaryGroup E (Fin n)` preserves
`rapidDecayAutomorphicSubmodule S`. -/
theorem rightFiniteRep_mem_rapidDecayAutomorphicSubmodule {n : ℕ} {s : Fin n → ℤˣ}
    (S : FramedHermitianSpace E s) [MeasurableSpace (adelicUnitaryGroup E s)]
    [MeasurableMul₂ (adelicUnitaryGroup E s)] (g : finiteAdelicUnitaryGroup E (Fin n))
    {z : adelicUnitaryGroup E s → ℂ} (hz : z ∈ rapidDecayAutomorphicSubmodule S) :
    adelicUnitaryGroup.rightFiniteRep s g z ∈ rapidDecayAutomorphicSubmodule S := by
  have hfun : adelicUnitaryGroup.rightFiniteRep s g z =
      fun x ↦ z (x * adelicUnitaryGroup.ofFinite E s g) :=
    funext fun x ↦ adelicUnitaryGroup.rightFiniteRep_apply s g z x
  rw [mem_rapidDecayAutomorphicSubmodule_iff, hfun]
  exact ⟨hz.1.comp (measurable_id.mul_const _),
    hz.2.1.comp_mul_right (adelicUnitaryGroup.ofFinite E s g),
    fun γ hγ x ↦ by simp [mul_assoc, hz.2.2 γ hγ]⟩

/-- The right-translation representation of `finiteAdelicUnitaryGroup E (Fin n)` on
`rapidDecayAutomorphicSubmodule S`. -/
def rapidDecayAutomorphicRep {n : ℕ} {s : Fin n → ℤˣ}
    (S : FramedHermitianSpace E s) [MeasurableSpace (adelicUnitaryGroup E s)]
    [MeasurableMul₂ (adelicUnitaryGroup E s)] :
    Representation ℂ (finiteAdelicUnitaryGroup E (Fin n)) (rapidDecayAutomorphicSubmodule S) where
  toFun g := (adelicUnitaryGroup.rightFiniteRep s g).restrict fun _ hz ↦
    rightFiniteRep_mem_rapidDecayAutomorphicSubmodule S g hz
  map_one' := by ext z x; simp
  map_mul' g₁ g₂ := by ext z x; simp [mul_assoc]

/-- Coercion of `rapidDecayAutomorphicRep` to functions on `G(s)`. -/
@[simp]
theorem coe_rapidDecayAutomorphicRep_apply {n : ℕ} {s : Fin n → ℤˣ}
    (S : FramedHermitianSpace E s) [MeasurableSpace (adelicUnitaryGroup E s)]
    [MeasurableMul₂ (adelicUnitaryGroup E s)] (g : finiteAdelicUnitaryGroup E (Fin n))
    (z : rapidDecayAutomorphicSubmodule S) :
    ((rapidDecayAutomorphicRep S g z : rapidDecayAutomorphicSubmodule S) :
        adelicUnitaryGroup E s → ℂ) =
      adelicUnitaryGroup.rightFiniteRep s g z.val := by
  rfl

/-- The `ℂ`-bilinear theta-lift pairing `W.spaceOfData (pairSigns t s) →ₗ[ℂ] V_S →ₗ[ℂ] (G(t) → ℂ)`
associated to a theta kernel `Θ` and cutoff measure `S.rationalPoints.cutoffMeasure μ`. -/
def thetaLiftBilinear {Φ : CMType E} (W : WeilData Φ) {m n : ℕ}
    {s : Fin n → ℤˣ} {t : Fin m → ℤˣ}
    {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t}
    (Θ : FramedHermitianSpace.ThetaKernel S T (W.spaceOfData (pairSigns t s)))
    [MeasurableSpace (adelicUnitaryGroup E s)] [OpensMeasurableSpace (adelicUnitaryGroup E s)]
    [Countable S.rationalPoints]
    (μ : Measure (adelicUnitaryGroup E s))
    [HasOrbitCutoff (Measure.count : Measure S.rationalPoints) (adelicUnitaryGroup E s)]
    [IsFiniteMeasure (S.rationalPoints.cutoffMeasure μ)] :
    W.spaceOfData (pairSigns t s) →ₗ[ℂ] rapidDecayAutomorphicSubmodule S →ₗ[ℂ]
      (adelicUnitaryGroup E t → ℂ) where
  toFun φ :=
    { toFun z := Θ.lift (S.rationalPoints.cutoffMeasure μ) φ z.val
      map_add' z₁ z₂ := funext fun h ↦
        Θ.lift_add _ φ
          (Θ.integrable_theta_omega_mul _ z₁.property.2.1
            z₁.property.1.aestronglyMeasurable φ h)
          (Θ.integrable_theta_omega_mul _ z₂.property.2.1
            z₂.property.1.aestronglyMeasurable φ h)
      map_smul' c z := funext fun h ↦ Θ.lift_smul _ φ c z.val h }
  map_add' φ₁ φ₂ := by
    ext z h
    exact Θ.lift_add_datum _
      (Θ.integrable_theta_omega_mul _ z.property.2.1 z.property.1.aestronglyMeasurable φ₁ h)
      (Θ.integrable_theta_omega_mul _ z.property.2.1 z.property.1.aestronglyMeasurable φ₂ h)
  map_smul' c φ := by
    ext z h
    exact Θ.lift_smul_datum _ c φ z.val h

/-- Evaluation of `thetaLiftBilinear`. -/
@[simp]
theorem thetaLiftBilinear_apply {Φ : CMType E} (W : WeilData Φ) {m n : ℕ}
    {s : Fin n → ℤˣ} {t : Fin m → ℤˣ}
    {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t}
    (Θ : FramedHermitianSpace.ThetaKernel S T (W.spaceOfData (pairSigns t s)))
    [MeasurableSpace (adelicUnitaryGroup E s)] [OpensMeasurableSpace (adelicUnitaryGroup E s)]
    [Countable S.rationalPoints]
    (μ : Measure (adelicUnitaryGroup E s))
    [HasOrbitCutoff (Measure.count : Measure S.rationalPoints) (adelicUnitaryGroup E s)]
    [IsFiniteMeasure (S.rationalPoints.cutoffMeasure μ)]
    (φ : W.spaceOfData (pairSigns t s)) (z : rapidDecayAutomorphicSubmodule S) :
    thetaLiftBilinear W Θ μ φ z = Θ.lift (S.rationalPoints.cutoffMeasure μ) φ z.val := by
  rfl

/-- Left invariance of `thetaLiftBilinear` under `(pairWeilRepLeft, rapidDecayAutomorphicRep)`. -/
theorem thetaLiftBilinear_pairWeilRepLeft {Φ : CMType E} (W : WeilData Φ)
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {m n : ℕ}
    {s : Fin n → ℤˣ} {t : Fin m → ℤˣ} {a b : normOneAutomorphicCharacters E}
    {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t}
    (Θ : FramedHermitianSpace.ThetaKernel S T (W.spaceOfData (pairSigns t s)))
    (hΘ : Θ.ω = W.pairWeilRep s t a b h₄ h₇)
    [MeasurableSpace (adelicUnitaryGroup E s)] [OpensMeasurableSpace (adelicUnitaryGroup E s)]
    [MeasurableMul₂ (adelicUnitaryGroup E s)] [Countable S.rationalPoints]
    (μ : Measure (adelicUnitaryGroup E s)) [SFinite μ] [μ.IsMulRightInvariant]
    [SMulInvariantMeasure S.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure S.rationalPoints) (adelicUnitaryGroup E s)]
    [IsFiniteMeasure (S.rationalPoints.cutoffMeasure μ)]
    (g : finiteAdelicUnitaryGroup E (Fin n)) (φ : W.spaceOfData (pairSigns t s))
    (z : rapidDecayAutomorphicSubmodule S) :
    thetaLiftBilinear W Θ μ (W.pairWeilRepLeft s t a b h₄ h₇ g φ)
        (rapidDecayAutomorphicRep S g z) =
      thetaLiftBilinear W Θ μ φ z := by
  ext h
  have hlt := Θ.lift_omega_comp_mul_right (μ := μ) z.property.1 z.property.2.2 φ
    (adelicUnitaryGroup.ofFinite E s g) 1 h
  rw [mul_one, hΘ] at hlt
  have hfun : (rapidDecayAutomorphicRep S g z).val =
      fun x ↦ z.val (x * adelicUnitaryGroup.ofFinite E s g) :=
    funext fun x ↦ adelicUnitaryGroup.rightFiniteRep_apply s g z.val x
  simpa only [thetaLiftBilinear_apply, pairWeilRepLeft_apply, hfun] using hlt

/-- Right equivariance of `thetaLiftBilinear` under `(pairWeilRepRight, rightFiniteRep)`. -/
theorem thetaLiftBilinear_pairWeilRepRight {Φ : CMType E} (W : WeilData Φ)
    {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {m n : ℕ}
    {s : Fin n → ℤˣ} {t : Fin m → ℤˣ} {a b : normOneAutomorphicCharacters E}
    {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t}
    (Θ : FramedHermitianSpace.ThetaKernel S T (W.spaceOfData (pairSigns t s)))
    (hΘ : Θ.ω = W.pairWeilRep s t a b h₄ h₇)
    [MeasurableSpace (adelicUnitaryGroup E s)] [OpensMeasurableSpace (adelicUnitaryGroup E s)]
    [Countable S.rationalPoints]
    (μ : Measure (adelicUnitaryGroup E s))
    [HasOrbitCutoff (Measure.count : Measure S.rationalPoints) (adelicUnitaryGroup E s)]
    [IsFiniteMeasure (S.rationalPoints.cutoffMeasure μ)]
    (k' : finiteAdelicUnitaryGroup E (Fin m)) (φ : W.spaceOfData (pairSigns t s))
    (z : rapidDecayAutomorphicSubmodule S) :
    thetaLiftBilinear W Θ μ (W.pairWeilRepRight s t a b h₄ h₇ k' φ) z =
      adelicUnitaryGroup.rightFiniteRep t k' (thetaLiftBilinear W Θ μ φ z) := by
  ext h
  simpa [thetaLiftBilinear_apply, hΘ] using (Θ.lift_mul_right (S.rationalPoints.cutoffMeasure μ)
    φ z.val h (adelicUnitaryGroup.ofFinite E t k')).symm

/-! ### Hecke polynomial transfer for theta lifts -/

variable {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **Theta-lift operator transfer.** Let `Θ` be a theta kernel whose representation is
`W.pairWeilRep s t a b h₄ h₇`, and let `ν = S.rationalPoints.cutoffMeasure μ` for a right-invariant
measure `μ` on `G(s)`. For `f` fixed by `W.projOn (pairSigns t s) {w}` and a measurable
`Γ_S`-invariant function `y` on `G(s)` of rapid decay spherical at `w`, the theta lift
`Θ.lift ν f y` is spherical at `w` and satisfies
`P_w(X) (Θ.lift ν f y) = qPochhammer (α X) q k • Θ.lift ν f (P_w(q^k α β⁻¹ X) y)`. -/
theorem splitHeckePolyEval_thetaLift_eq {m n k : ℕ} (hmn : m = n + k)
    {s : Fin n → ℤˣ} {t : Fin m → ℤˣ} {a b : normOneAutomorphicCharacters E}
    {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t}
    (Θ : FramedHermitianSpace.ThetaKernel S T (W.spaceOfData (pairSigns t s)))
    (hΘ : Θ.ω = W.pairWeilRep s t a b h₄ h₇)
    [MeasurableSpace (adelicUnitaryGroup E s)] [OpensMeasurableSpace (adelicUnitaryGroup E s)]
    [MeasurableMul₂ (adelicUnitaryGroup E s)] [Countable S.rationalPoints]
    {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ] [μ.IsMulRightInvariant]
    [SMulInvariantMeasure S.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure S.rationalPoints) (adelicUnitaryGroup E s)]
    [IsFiniteMeasure (S.rationalPoints.cutoffMeasure μ)]
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π)
    (ha : ∀ u : (w.adicCompletionIntegers E)ˣ,
      a.val (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w
        (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u))) = 1)
    (hb : ∀ u : (w.adicCompletionIntegers E)ˣ,
      b.val (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w
        (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u))) = 1)
    {f : W.spaceOfData (pairSigns t s)} (hf : W.projOn (pairSigns t s) {w} f = f)
    {y : adelicUnitaryGroup E s → ℂ} (hym : Measurable y) (hy_rd : S.HasRapidDecay y)
    (hy_inv : ∀ γ ∈ S.rationalPoints, ∀ g, y (γ * g) = y g)
    (hy_sph : y ∈ (adelicUnitaryGroup.rightFiniteRep s).splitSphericalVectors w hw) (X : ℂ) :
    Θ.lift (S.rationalPoints.cutoffMeasure μ) f y ∈
        (adelicUnitaryGroup.rightFiniteRep t).splitSphericalVectors w hw ∧
      (adelicUnitaryGroup.rightFiniteRep t).splitHeckePolyEval w hw X
          (Θ.lift (S.rationalPoints.cutoffMeasure μ) f y) =
        qPochhammer
            (W.frobeniusValue (normOneCharacterToCircle a) n w
              ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩ * X)
            (Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) k •
          Θ.lift (S.rationalPoints.cutoffMeasure μ) f
            ((adelicUnitaryGroup.rightFiniteRep s).splitHeckePolyEval w hw
              ((Nat.card (𝓞 E ⧸ w.asIdeal) : ℂ) ^ k *
                W.frobeniusValue (normOneCharacterToCircle a) n w
                  ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩ *
                (W.frobeniusValue (normOneCharacterToCircle b) m w
                  ⟨π, isUniformizer_of_irreducible (E := E) hϖ hπ⟩)⁻¹ *
                X) y) := by
  let y_sub : rapidDecayAutomorphicSubmodule S := ⟨y, hym, hy_rd, hy_inv⟩
  have hy_sub_sph : y_sub ∈ (rapidDecayAutomorphicRep S).splitSphericalVectors w hw := by
    rw [Representation.mem_splitSphericalVectors_iff] at hy_sph ⊢
    intro g hg
    exact Subtype.ext (hy_sph g hg)
  have hsub := W.splitHeckePolyEval_bilinear_eq h₄ h₇ hmn hw hϖ hπ ha hb
    (thetaLiftBilinear W Θ μ)
    (fun g φ z ↦ thetaLiftBilinear_pairWeilRepLeft W h₄ h₇ Θ hΘ μ _ φ z)
    (fun k' φ z ↦ thetaLiftBilinear_pairWeilRepRight W h₄ h₇ Θ hΘ μ _ φ z)
    hf hy_sub_sph X
  have hsub_val (c : ℂ) :
      ((rapidDecayAutomorphicRep S).splitHeckePolyEval w hw c y_sub).val =
        (adelicUnitaryGroup.rightFiniteRep s).splitHeckePolyEval w hw c y :=
    Representation.map_splitHeckePolyEval_apply (ρ := rapidDecayAutomorphicRep S)
      (ρ' := adelicUnitaryGroup.rightFiniteRep s) hw (rapidDecayAutomorphicSubmodule S).subtype
      (fun g z ↦ coe_rapidDecayAutomorphicRep_apply S _ z) c y_sub
  simpa only [thetaLiftBilinear_apply, hsub_val] using hsub

/-- **Theta-lift Hecke polynomial transfer.** Under the hypotheses of
`splitHeckePolyEval_thetaLift_eq`, if `y` has split Hecke polynomial `P_S` at `w` under right
translation, then `Θ.lift ν f y` has split Hecke polynomial
`(∏ r ∈ Finset.range k, (X - C (q^r * α))) * P_S.scaleRoots (q^k α β⁻¹)` at `w`. -/
theorem hasSplitHeckePolynomialAt_thetaLift {m n k : ℕ} (hmn : m = n + k)
    {s : Fin n → ℤˣ} {t : Fin m → ℤˣ} {a b : normOneAutomorphicCharacters E}
    {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t}
    (Θ : FramedHermitianSpace.ThetaKernel S T (W.spaceOfData (pairSigns t s)))
    (hΘ : Θ.ω = W.pairWeilRep s t a b h₄ h₇)
    [MeasurableSpace (adelicUnitaryGroup E s)] [OpensMeasurableSpace (adelicUnitaryGroup E s)]
    [MeasurableMul₂ (adelicUnitaryGroup E s)] [Countable S.rationalPoints]
    {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ] [μ.IsMulRightInvariant]
    [SMulInvariantMeasure S.rationalPoints (adelicUnitaryGroup E s) μ]
    [HasOrbitCutoff (Measure.count : Measure S.rationalPoints) (adelicUnitaryGroup E s)]
    [IsFiniteMeasure (S.rationalPoints.cutoffMeasure μ)]
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π)
    (ha : ∀ u : (w.adicCompletionIntegers E)ˣ,
      a.val (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w
        (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u))) = 1)
    (hb : ∀ u : (w.adicCompletionIntegers E)ˣ,
      b.val (ideleDivConj (IdeleGroup.ofAdicCompletion (𝓞 E) E w
        (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u))) = 1)
    {f : W.spaceOfData (pairSigns t s)} (hf : W.projOn (pairSigns t s) {w} f = f)
    {y : adelicUnitaryGroup E s → ℂ} (hym : Measurable y) (hy_rd : S.HasRapidDecay y)
    (hy_inv : ∀ γ ∈ S.rationalPoints, ∀ g, y (γ * g) = y g)
    {P_S : ℂ[X]} (hP : (adelicUnitaryGroup.rightFiniteRep s).HasSplitHeckePolynomialAt w hw y P_S) :
    (adelicUnitaryGroup.rightFiniteRep t).HasSplitHeckePolynomialAt w hw
      (Θ.lift (S.rationalPoints.cutoffMeasure μ) f y)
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
  let y_sub : rapidDecayAutomorphicSubmodule S := ⟨y, hym, hy_rd, hy_inv⟩
  have hy_sub_P : (rapidDecayAutomorphicRep S).HasSplitHeckePolynomialAt w hw y_sub P_S := by
    rw [Representation.hasSplitHeckePolynomialAt_iff] at hP ⊢
    rcases hP with ⟨hy_sph, ev, rfl, hev⟩
    refine ⟨?_, ev, rfl, fun j ↦ Subtype.ext ?_⟩
    · rw [Representation.mem_splitSphericalVectors_iff] at hy_sph ⊢
      intro g hg
      exact Subtype.ext (hy_sph g hg)
    · have heq := Representation.map_splitHeckeOperator_apply (ρ := rapidDecayAutomorphicRep S)
        (ρ' := adelicUnitaryGroup.rightFiniteRep s) hw (rapidDecayAutomorphicSubmodule S).subtype
        (fun g z ↦ coe_rapidDecayAutomorphicRep_apply S _ z) j y_sub
      exact heq.trans (hev j)
  simpa only [thetaLiftBilinear_apply] using W.hasSplitHeckePolynomialAt_bilinear h₄ h₇ hmn hw
    hϖ hπ ha hb (thetaLiftBilinear W Θ μ)
    (fun g φ z ↦ thetaLiftBilinear_pairWeilRepLeft W h₄ h₇ Θ hΘ μ _ φ z)
    (fun k' φ z ↦ thetaLiftBilinear_pairWeilRepRight W h₄ h₇ Θ hΘ μ _ φ z) hf hy_sub_P

end TauCeti.WeilData
