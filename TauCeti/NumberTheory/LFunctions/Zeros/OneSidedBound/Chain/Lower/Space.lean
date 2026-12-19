/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Gram
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Level
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GluedFrame
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder

/-!
# Framed hermitian spaces of the lower theta chain

At each stage `j`, the lower space `Y_j` of the theta lift chain is a framed hermitian space
(`TauCeti.FramedHermitianSpace`) over the cyclotomic host `E = P.hostField (22 * D.e)` with
Gram matrix `lowerChainGram`. For `j ≥ m` all signs are `+1` and the space is standard
(`gram = 1`, `frame = (1, 1)`). For `j < m`, given a sign vector `ε` with `⌊(m - j) / 2⌋` entries
`-1`, a unitary finite idele `u`, a finite idele `a`, and a level idele `π` with `π * star π = N`,
the finite frame is the glued basis `lowerChainGluedBasis` multiplied on the right by an integral
invertible matrix `k ∈ GL_n(Ô)` that reduces to `1` at every chosen auxiliary place.

This file is parametrized by `(ε, u, a, π)` so it builds independently of the specific chain
ideles and sign vectors; specializing them yields the lower spaces `Y_j` of the chain.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.lowerChainGluedEquiv`: isolates the last definite
  coordinate as `Unit` for `j < m`, matching the index type of `gradedGluedBasis`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainGluedBasis`: the glued basis on the lower-space
  coordinates for `j < m`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainSpace`: the framed hermitian space `Y_j`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.gram_lowerChainSpace`: the Gram matrix of
  `lowerChainSpace` is `lowerChainGram`.
* `TauCeti.OneSidedBound.AdmissibleData.frame_lowerChainSpace_of_le`: for `m ≤ j`, the space is
  standard (`frame = (1, 1)`).
* `TauCeti.OneSidedBound.AdmissibleData.exists_frame_snd_lowerChainSpace_of_lt`: for `j < m`,
  the finite frame is `lowerChainGluedBasis` times an integral matrix reducing to `1` at every
  auxiliary place.

## Provenance

Adapted from `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`, `New.Data.spaceY`,
`New.Data.isStd_spaceY_of_le`, `New.Data.spaceY_gram_eq`, and `New.Data.exists_spaceY_xFin_eq` in
`New/UpperBound/Objects/Rows.lean` of [lsernau/grh-lean][short-proof] (Apache 2.0, Copyright
2026 Anthropic, PBC, commit `72fead1`), here parametrized by any sign vector with `⌊(m - j) / 2⌋`
entries `-1` and any ideles `(u, a, π)` with `π * star π = N`.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Rows.lean
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NNReal NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "m" => (2 ^ D.e : ℕ)
local notation "E" => P.hostField (22 * D.e)
local notation "Y" j => Fin (D.lowerChainDefiniteRank j) ⊕ Fin (D.lowerChainStringLength j)

/-- Before the terminal stage, the definite block of the lower space has positive rank. -/
theorem lowerChainDefiniteRank_pos {j : ℕ} (hj : j < m) : 0 < D.lowerChainDefiniteRank j := by
  have hm := D.chainLength_le_rank
  rw [D.lowerChainDefiniteRank_of_lt hj]
  omega

/-- Reindexing the lower-space coordinates for `j < m` so that the last definite coordinate is
isolated as `Unit`, matching the index type of `gradedGluedBasis`. -/
def lowerChainGluedEquiv {j : ℕ} (hj : j < m) :
    (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit) ⊕ Fin (D.lowerChainStringLength j) ≃ Y j :=
  Equiv.sumCongr
    ((Equiv.optionEquivSumPUnit (Fin (D.lowerChainDefiniteRank j - 1))).symm.trans <|
      finSuccEquivLast.symm.trans (finCongr (Nat.sub_add_cancel (D.lowerChainDefiniteRank_pos hj))))
    (Equiv.refl _)

/-- The glued basis on the lower-space coordinates for `j < m`, obtained by reindexing
`gradedGluedBasis` along `lowerChainGluedEquiv`. -/
def lowerChainGluedBasis {j : ℕ} (hj : j < m) (u : unitary 𝔸ᶠ[E]) (a π : 𝔸ᶠ[E]ˣ) :
    Matrix (Y j) (Y j) 𝔸ᶠ[E] :=
  Matrix.reindex (D.lowerChainGluedEquiv hj) (D.lowerChainGluedEquiv hj)
    (gradedGluedBasis (Fin (D.lowerChainDefiniteRank j - 1)) (D.lowerChainStringLength j) u a π)

private theorem reindex_gradedGram_lowerChainGluedEquiv (R : Type*) [AddGroupWithOne R] {j : ℕ}
    (hj : j < m) :
    Matrix.reindex (D.lowerChainGluedEquiv hj) (D.lowerChainGluedEquiv hj)
        (gradedGram (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit)
          (D.lowerChainStringLength j) (D.N : R)) =
      D.lowerChainGram R j := by
  ext i k
  cases i <;> cases k <;> simp [lowerChainGluedEquiv, lowerChainGram_def, Matrix.one_apply]

private theorem exists_lowerChainSpace_of_le {j : ℕ} (hj : m ≤ j) {ε : (Y j) → ℤˣ}
    (hε : (Finset.univ.filter fun i ↦ ε i = -1).card = (m - j) / 2) :
    ∃ V : FramedHermitianSpace E ε, V.gram = D.lowerChainGram E j ∧ V.gram = 1 ∧
      V.frame = (1, 1) := by
  have hε_one : ∀ i, ε i = 1 := by
    intro i
    have hcard : (Finset.univ.filter fun k ↦ ε k = -1).card = 0 := by
      rw [hε, Nat.sub_eq_zero_of_le hj, Nat.zero_div]
    have hempty : (Finset.univ.filter fun k ↦ ε k = -1) = ∅ := Finset.card_eq_zero.mp hcard
    have hne : ε i ≠ -1 := fun hi ↦
      Finset.notMem_empty i (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    exact (Int.units_eq_one_or (ε i)).resolve_right hne
  refine ⟨⟨1, (1, 1), ?_, ?_⟩, (D.lowerChainGram_eq_one_of_le E (by omega)).symm, rfl, rfl⟩
  · simp only [Units.val_one, star_one, mul_one, Matrix.map_one _ (map_zero _) (map_one _)]
    ext i k
    by_cases hik : i = k <;> simp [hik, hε_one, Matrix.one_apply]
  · simp [Matrix.map_one _ (map_zero _) (map_one _)]

private theorem reindex_lowerChainSpace_of_lt {j : ℕ} (hj : j < m) {ε : (Y j) → ℤˣ}
    (u : unitary 𝔸ᶠ[E]) (a π : 𝔸ᶠ[E]ˣ)
    (V₀ : FramedHermitianSpace E (fun i ↦ ε (D.lowerChainGluedEquiv hj i)))
    (hgram₀ : V₀.gram = gradedGram (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit)
      (D.lowerChainStringLength j) (D.N : E))
    (k₀ : GL ((Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit) ⊕ Fin (D.lowerChainStringLength j))
      (integralAdeles (𝓞 E) E))
    (hred₀ : integralGLResiduePi E _ (fun w : D.auxiliaryPrimePlaces ↦ w.val) k₀ = 1)
    (hxFin₀ : (V₀.frame.2 : Matrix _ _ 𝔸ᶠ[E]) =
      gradedGluedBasis (Fin (D.lowerChainDefiniteRank j - 1))
        (D.lowerChainStringLength j) u a π * (integralGL E _ k₀).val) :
    ∃ V : FramedHermitianSpace E ε,
      V.gram = D.lowerChainGram E j ∧
      ∃ k : GL (Y j) (integralAdeles (𝓞 E) E),
        integralGLResiduePi E (Y j) (fun w : D.auxiliaryPrimePlaces ↦ w.val) k = 1 ∧
        (V.frame.2 : Matrix (Y j) (Y j) 𝔸ᶠ[E]) =
          D.lowerChainGluedBasis hj u a π * (integralGL E (Y j) k).val := by
  let e := D.lowerChainGluedEquiv hj
  let reInf := Matrix.reindexAlgEquiv (InfiniteAdeleRing E) (InfiniteAdeleRing E) e
  let reFin := Matrix.reindexAlgEquiv 𝔸ᶠ[E] 𝔸ᶠ[E] e
  let reInt := Matrix.reindexAlgEquiv (integralAdeles (𝓞 E) E) (integralAdeles (𝓞 E) E) e
  let k : GL (Y j) (integralAdeles (𝓞 E) E) := Units.map reInt.toMonoidHom k₀
  let xInf : GL (Y j) (InfiniteAdeleRing E) := Units.map reInf.toMonoidHom V₀.frame.1
  let xFin : GL (Y j) 𝔸ᶠ[E] := Units.map reFin.toMonoidHom V₀.frame.2
  have hJ : Matrix.reindex e e V₀.gram = D.lowerChainGram E j := by
    rw [hgram₀, D.reindex_gradedGram_lowerChainGluedEquiv E hj]
  refine ⟨⟨D.lowerChainGram E j, (xInf, xFin), ?_, ?_⟩, rfl, k, ?_, ?_⟩
  · have h1 := congrArg reInf V₀.star_mul_gram_mul_fst
    rw [map_mul, map_mul] at h1
    have hdiag : reInf (diagonal fun i ↦ ((ε (e i) : ℤ) : InfiniteAdeleRing E)) =
        diagonal fun i ↦ ((ε i : ℤ) : InfiniteAdeleRing E) := by
      ext i₁ i₂; simp [reInf, Matrix.diagonal_apply]
    have hstar : reInf (star (V₀.frame.1 : Matrix _ _ (InfiniteAdeleRing E))) =
        star (xInf : Matrix (Y j) (Y j) (InfiniteAdeleRing E)) := by
      simp [reInf, xInf, star_eq_conjTranspose]
    have hmap : reInf (V₀.gram.map (algebraMap E (InfiniteAdeleRing E))) =
        (D.lowerChainGram E j).map (algebraMap E (InfiniteAdeleRing E)) := by
      rw [← hJ]; ext i₁ i₂; simp [reInf]
    rwa [hdiag, hstar, hmap] at h1
  · have h1 := congrArg reFin V₀.star_mul_gram_mul_snd
    rw [map_mul, map_mul, map_one] at h1
    have hstar : reFin (star (V₀.frame.2 : Matrix _ _ 𝔸ᶠ[E])) =
        star (xFin : Matrix (Y j) (Y j) 𝔸ᶠ[E]) := by
      simp [reFin, xFin, star_eq_conjTranspose]
    have hmap : reFin (V₀.gram.map (algebraMap E 𝔸ᶠ[E])) =
        (D.lowerChainGram E j).map (algebraMap E 𝔸ᶠ[E]) := by
      rw [← hJ]; ext i₁ i₂; simp [reFin]
    rwa [hstar, hmap] at h1
  · funext w
    apply Units.ext
    ext a₁ a₂
    have hw := congrFun (congrFun (congrArg (fun g : GL _ _ ↦ g.val) (congrFun hred₀ w))
      (e.symm a₁)) (e.symm a₂)
    simpa [k, reInt, integralGLResiduePi_apply, Matrix.one_apply] using hw
  · change reFin (V₀.frame.2 : Matrix _ _ 𝔸ᶠ[E]) =
      D.lowerChainGluedBasis hj u a π * (integralGL E (Y j) k).val
    rw [hxFin₀, map_mul]
    congr 1
    ext a₁ a₂
    simp [k, reFin, reInt, integralGL_apply]

private theorem exists_lowerChainSpace_of_lt {j : ℕ} (hj : j < m) {ε : (Y j) → ℤˣ}
    (hε : (Finset.univ.filter fun i ↦ ε i = -1).card = (m - j) / 2)
    (u : unitary 𝔸ᶠ[E]) (a π : 𝔸ᶠ[E]ˣ) (hπ : (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]) = D.N) :
    ∃ V : FramedHermitianSpace E ε,
      V.gram = D.lowerChainGram E j ∧
      ∃ k : GL (Y j) (integralAdeles (𝓞 E) E),
        integralGLResiduePi E (Y j) (fun w : D.auxiliaryPrimePlaces ↦ w.val) k = 1 ∧
        (V.frame.2 : Matrix (Y j) (Y j) 𝔸ᶠ[E]) =
          D.lowerChainGluedBasis hj u a π * (integralGL E (Y j) k).val := by
  let e := D.lowerChainGluedEquiv hj
  have h4dvd : 4 ∣ P.q₁ (22 * D.e) :=
    (by decide : 4 ∣ 5040).trans (P.five_thousand_forty_dvd_q₁ (22 * D.e))
  have h7dvd : 7 ∣ P.q₁ (22 * D.e) :=
    (by decide : 7 ∣ 5040).trans (P.five_thousand_forty_dvd_q₁ (22 * D.e))
  have h₄ : IsPrimitiveRoot (P.hostRoot (22 * D.e) ^ (P.q₁ (22 * D.e) / 4)) 4 := by
    have hq4 : P.q₁ (22 * D.e) / 4 ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (P.q₁_pos _) h4dvd) (by decide)).ne'
    simpa only [Nat.div_div_self h4dvd (P.q₁_pos _).ne'] using
      (P.isPrimitiveRoot_hostRoot (22 * D.e)).pow_of_dvd hq4 (Nat.div_dvd_of_dvd h4dvd)
  have h₇ : IsPrimitiveRoot (P.hostRoot (22 * D.e) ^ (P.q₁ (22 * D.e) / 7)) 7 := by
    have hq7 : P.q₁ (22 * D.e) / 7 ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (P.q₁_pos _) h7dvd) (by decide)).ne'
    simpa only [Nat.div_div_self h7dvd (P.q₁_pos _).ne'] using
      (P.isPrimitiveRoot_hostRoot (22 * D.e)).pow_of_dvd hq7 (Nat.div_dvd_of_dvd h7dvd)
  have hconj : ∀ i k : D.auxiliaryPrimePlaces, i.val.conjPlace ≠ k.val := fun i k h ↦
    D.conjPlace_notMem_auxiliaryPrimePlaces i.property (h ▸ k.property)
  have hε' : (Finset.univ.filter fun i ↦ ε (e i) = -1).card =
      (D.lowerChainStringLength j + 1) / 2 := by
    have hcard : (Finset.univ.filter fun i ↦ ε (e i) = -1).card =
        (Finset.univ.filter fun i ↦ ε i = -1).card :=
      Finset.card_bij (fun i _ ↦ e i) (fun _ hi ↦ by simpa using hi)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun k hk ↦ ⟨e.symm k, by simpa using hk, e.apply_symm_apply k⟩)
    rw [hcard, hε, lowerChainStringLength_def]
    omega
  obtain ⟨V₀, hgram₀, k₀, hred₀, hxFin₀⟩ :=
    exists_framedHermitianSpace_gradedGram (Fin (D.lowerChainDefiniteRank j - 1))
      (D.lowerChainStringLength j) D.prime_N.pos h₄ h₇ hπ u a hconj hε'
  exact D.reindex_lowerChainSpace_of_lt hj u a π V₀ hgram₀ k₀ hred₀ hxFin₀

private theorem exists_lowerChainSpace (j : ℕ) {ε : (Y j) → ℤˣ}
    (hε : (Finset.univ.filter fun i ↦ ε i = -1).card = (m - j) / 2)
    (u : unitary 𝔸ᶠ[E]) (a π : 𝔸ᶠ[E]ˣ) (hπ : (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]) = D.N) :
    ∃ V : FramedHermitianSpace E ε,
      V.gram = D.lowerChainGram E j ∧
      (m ≤ j → V.gram = 1 ∧ V.frame = (1, 1)) ∧
      ∀ hj : j < m,
        ∃ k : GL (Y j) (integralAdeles (𝓞 E) E),
          integralGLResiduePi E (Y j) (fun w : D.auxiliaryPrimePlaces ↦ w.val) k = 1 ∧
          (V.frame.2 : Matrix (Y j) (Y j) 𝔸ᶠ[E]) =
            D.lowerChainGluedBasis hj u a π * (integralGL E (Y j) k).val := by
  by_cases hj : m ≤ j
  · obtain ⟨V, hJ, h1, hf⟩ := D.exists_lowerChainSpace_of_le hj hε
    exact ⟨V, hJ, fun _ ↦ ⟨h1, hf⟩, fun hlt ↦ absurd hj hlt.not_ge⟩
  · replace hj : j < m := not_le.mp hj
    obtain ⟨V, hJ, hk⟩ := D.exists_lowerChainSpace_of_lt hj hε u a π hπ
    exact ⟨V, hJ, fun hle ↦ absurd hle hj.not_ge, fun _ ↦ hk⟩

/-- The framed hermitian space `Y_j` of the lower theta chain at stage `j`, for a sign vector `ε`
with `⌊(m - j) / 2⌋` entries `-1` and ideles `(u, a, π)` with `π * star π = N`. Its properties are
`gram_lowerChainSpace`, `frame_lowerChainSpace_of_le`, and
`exists_frame_snd_lowerChainSpace_of_lt`. -/
def lowerChainSpace (j : ℕ) {ε : (Y j) → ℤˣ}
    (hε : (Finset.univ.filter fun i ↦ ε i = -1).card = (m - j) / 2)
    (u : unitary 𝔸ᶠ[E]) (a π : 𝔸ᶠ[E]ˣ) (hπ : (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]) = D.N) :
    FramedHermitianSpace E ε :=
  (D.exists_lowerChainSpace j hε u a π hπ).choose

/-- The Gram matrix of `lowerChainSpace` at stage `j` is `lowerChainGram`. -/
theorem gram_lowerChainSpace (j : ℕ) {ε : (Y j) → ℤˣ}
    (hε : (Finset.univ.filter fun i ↦ ε i = -1).card = (m - j) / 2)
    (u : unitary 𝔸ᶠ[E]) (a π : 𝔸ᶠ[E]ˣ) (hπ : (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]) = D.N) :
    (D.lowerChainSpace j hε u a π hπ).gram = D.lowerChainGram E j :=
  (D.exists_lowerChainSpace j hε u a π hπ).choose_spec.1

/-- From the terminal stage on, `lowerChainSpace` has standard Gram matrix `1`. -/
theorem gram_lowerChainSpace_of_le {j : ℕ} (hj : m ≤ j) {ε : (Y j) → ℤˣ}
    (hε : (Finset.univ.filter fun i ↦ ε i = -1).card = (m - j) / 2)
    (u : unitary 𝔸ᶠ[E]) (a π : 𝔸ᶠ[E]ˣ) (hπ : (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]) = D.N) :
    (D.lowerChainSpace j hε u a π hπ).gram = 1 :=
  ((D.exists_lowerChainSpace j hε u a π hπ).choose_spec.2.1 hj).1

/-- From the terminal stage on, `lowerChainSpace` has standard adelic frame `(1, 1)`. -/
theorem frame_lowerChainSpace_of_le {j : ℕ} (hj : m ≤ j) {ε : (Y j) → ℤˣ}
    (hε : (Finset.univ.filter fun i ↦ ε i = -1).card = (m - j) / 2)
    (u : unitary 𝔸ᶠ[E]) (a π : 𝔸ᶠ[E]ˣ) (hπ : (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]) = D.N) :
    (D.lowerChainSpace j hε u a π hπ).frame = (1, 1) :=
  ((D.exists_lowerChainSpace j hε u a π hπ).choose_spec.2.1 hj).2

/-- Before the terminal stage, the finite frame of `lowerChainSpace` is `lowerChainGluedBasis`
multiplied on the right by an integral invertible matrix reducing to `1` at every chosen
auxiliary place. -/
theorem exists_frame_snd_lowerChainSpace_of_lt {j : ℕ} (hj : j < m) {ε : (Y j) → ℤˣ}
    (hε : (Finset.univ.filter fun i ↦ ε i = -1).card = (m - j) / 2)
    (u : unitary 𝔸ᶠ[E]) (a π : 𝔸ᶠ[E]ˣ) (hπ : (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]) = D.N) :
    ∃ k : GL (Y j) (integralAdeles (𝓞 E) E),
      integralGLResiduePi E (Y j) (fun w : D.auxiliaryPrimePlaces ↦ w.val) k = 1 ∧
      ((D.lowerChainSpace j hε u a π hπ).frame.2 : Matrix (Y j) (Y j) 𝔸ᶠ[E]) =
        D.lowerChainGluedBasis hj u a π * (integralGL E (Y j) k).val :=
  (D.exists_lowerChainSpace j hε u a π hπ).choose_spec.2.2 hj

end TauCeti.OneSidedBound.AdmissibleData
