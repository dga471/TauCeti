/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.PartialMean
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Cocompact
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.MatrixUniqueness

/-!
# Exchange laws for partial means and shifted means

Let `E` be a CM field, `V` and `V₀` framed hermitian spaces, `D` a rational isotropic splitting
of `V` over `V₀` along `p`, and `u`, `v` isotropic columns of the core `V₀` over `E` with
`uᴴ J₀ v = 1`. Let `f` be an automorphic function on `G(V)` (continuous and left invariant under
the rational points `Γ_V`) and `T ∈ M_p(E)` invertible.

Exchanging the adelic line shifts `n_u(b)` and `n_v(a)` introduces the central element
`z_D (-(bᴴ a))` (`TauCeti.IsotropicSplitting.adelicLineShift_mul_adelicLineShift`), which
multiplies the Fourier coefficient `f_{D,T}` by `ψ (tr (T · (-(bᴴ a))))`
(`TauCeti.IsotropicSplitting.centerCoeff_adelicLineShift_mul_adelicLineShift`).
Consequently, for a rational row `r ∈ M_{1 × p}(E)`, evaluating the shifted mean
`φ⁺_g(r + a)` extracts the Fourier coefficient at `-(T * rᴴ)` of `b ↦ f_{D,T}(n_u(b) n_v(a) g)`
(`TauCeti.IsotropicSplitting.shiftedMean_rat_add`). When `det T ≠ 0`, these labels range over
all rational `p × 1` matrices, so Fourier uniqueness on the adelic matrix quotient implies that
any proportionality `φ⁺_{g'} = c • φ⁺_g` passes to the coefficients `f_{D,T}(n_u(b) n_v(a) ·)`
and to the opposite shifted mean `φ⁻` obtained by swapping `u` and `v`.

## Main results

* `TauCeti.IsotropicSplitting.centerCoeff_eq_mul_of_shiftedMean_eq_smul`: if `det T ≠ 0` and
  `φ⁺_{g'} = c • φ⁺_g`, then `f_{D,T}(n_u(b) n_v(a) g') = c * f_{D,T}(n_u(b) n_v(a) g)` for all
  adelic rows `a`, `b`.
* `TauCeti.IsotropicSplitting.shiftedMean_swap_eq_smul`: under the same hypotheses,
  `φ⁻_{g'} = c • φ⁻_g`.
* `TauCeti.IsotropicSplitting.centerCoeff_eq_zero_of_shiftedMean_eq_zero`,
  `TauCeti.IsotropicSplitting.shiftedMean_swap_eq_zero`: the vanishing corollaries (`c = 0`).

## Provenance

Adapts `New.Space.Splitting.centreCoeff_eq_mul_of_shiftedMean_eq_smul`,
`New.Space.Splitting.shiftedMean_symm_eq_smul`,
`New.Space.Splitting.centreCoeff_eq_zero_of_shiftedMean_eq_zero`,
`New.Space.Splitting.shiftedMean_symm_eq_zero`, and `New.Space.Splitting.shiftedMean_rat_add` in
`src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean` of [ShortProof]
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), restated in the core-column parametrisation of
`TauCeti.IsotropicSplitting.partialMean` and `TauCeti.IsotropicSplitting.shiftedMean`.
-/

public noncomputable section

open Matrix MeasureTheory NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {j : Eˣ} (hj : star (j : E) = -j)

private theorem map_conjTranspose_fst {a b : Type*} (M : Matrix a b E) :
    (M.map (algebraMap E (InfiniteAdeleRing E)))ᴴ =
      Mᴴ.map (algebraMap E (InfiniteAdeleRing E)) := by
  ext i k
  simp [Matrix.conjTranspose_apply]

private theorem map_conjTranspose_snd {a b : Type*} (M : Matrix a b E) :
    (M.map (algebraMap E 𝔸ᶠ[E]))ᴴ = Mᴴ.map (algebraMap E 𝔸ᶠ[E]) := by
  ext i k
  simp [Matrix.conjTranspose_apply]

/-! ### Central elements and line shifts -/

private theorem adelicCenter_eq_adelicUnipotent
    (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicCenter M = D.adelicUnipotent hj 0
      (-(algebraMap E (InfiniteAdeleRing E) j • (M.1 - M.1ᴴ)),
       -(algebraMap E 𝔸ᶠ[E] j • (M.2 - M.2ᴴ))) := by
  have hj1 : star ((Units.map (algebraMap E (InfiniteAdeleRing E)).toMonoidHom j :
      (InfiniteAdeleRing E)ˣ) : InfiniteAdeleRing E) =
      -((Units.map (algebraMap E (InfiniteAdeleRing E)).toMonoidHom j :
        (InfiniteAdeleRing E)ˣ) : InfiniteAdeleRing E) := by
    change star (algebraMap E (InfiniteAdeleRing E) j) = -algebraMap E (InfiniteAdeleRing E) j
    rw [← infiniteAdeleConj_apply, infiniteAdeleConj_algebraMap, ← star_eq_complexConj, hj,
      map_neg]
  have hj2 : star ((Units.map (algebraMap E 𝔸ᶠ[E]).toMonoidHom j : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) =
      -((Units.map (algebraMap E 𝔸ᶠ[E]).toMonoidHom j : (𝔸ᶠ[E])ˣ) : 𝔸ᶠ[E]) := by
    change star (algebraMap E 𝔸ᶠ[E] j) = -algebraMap E 𝔸ᶠ[E] j
    rw [← finiteAdeleConj_apply, finiteAdeleConj_algebraMap, ← star_eq_complexConj, hj, map_neg]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [adelicCenter_fst, adelicUnipotent_fst]
    exact congrArg Subtype.val
      (D.infiniteSplitting.shear_eq_unipotent hj1 (X := M.1 - M.1ᴴ) (by simp [neg_sub]))
  · rw [adelicCenter_snd, adelicUnipotent_snd]
    exact congrArg (fun x ↦ ((MulEquiv.subgroupCongr unitaryGroupOf_one x : GL n 𝔸ᶠ[E])))
      (D.finiteSplitting.shear_eq_unipotent hj2 (X := M.2 - M.2ᴴ) (by simp [neg_sub]))

private theorem continuous_adelicCenter :
    Continuous (D.adelicCenter :
      Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E] → adelicUnitaryGroup E s) := by
  obtain ⟨z, hz⟩ := TauCeti.NumberField.IsCMField.exists_star_ne_self E
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Eˣ, star (j₀ : E) = -j₀ :=
    ⟨Units.mk0 (z - star z) (sub_ne_zero.mpr hz.symm), by simp⟩
  have hfun : D.adelicCenter = fun M ↦ D.adelicUnipotent hj₀ 0
      (-(algebraMap E (InfiniteAdeleRing E) j₀ • (M.1 - M.1ᴴ)),
       -(algebraMap E 𝔸ᶠ[E] j₀ • (M.2 - M.2ᴴ))) :=
    funext (D.adelicCenter_eq_adelicUnipotent hj₀)
  rw [hfun]
  refine (D.continuous_adelicUnipotent hj₀).comp (continuous_const.prodMk ?_)
  refine Continuous.prodMk ?_ ?_
  · exact ((continuous_const_smul (algebraMap E (InfiniteAdeleRing E) j₀)).comp
      (continuous_fst.sub continuous_fst.star)).neg
  · exact ((continuous_const_smul (algebraMap E 𝔸ᶠ[E] j₀)).comp
      (continuous_snd.sub continuous_snd.star)).neg

private theorem adelicCenter_mem_rationalPoints (q : Matrix p p E) :
    D.adelicCenter (q.map (algebraMap E _), q.map (algebraMap E _)) ∈ V.rationalPoints := by
  obtain ⟨z, hz⟩ := TauCeti.NumberField.IsCMField.exists_star_ne_self E
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Eˣ, star (j₀ : E) = -j₀ :=
    ⟨Units.mk0 (z - star z) (sub_ne_zero.mpr hz.symm), by simp⟩
  rw [D.adelicCenter_eq_adelicUnipotent hj₀]
  have h1 : -(algebraMap E (InfiniteAdeleRing E) j₀ •
        (q.map (algebraMap E (InfiniteAdeleRing E)) -
          (q.map (algebraMap E (InfiniteAdeleRing E)))ᴴ)) =
      (-((j₀ : E) • (q - qᴴ))).map (algebraMap E (InfiniteAdeleRing E)) := by
    ext i k
    simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, map_neg, map_mul, map_sub, algebraMap_star_comm]
  have h2 : -(algebraMap E 𝔸ᶠ[E] j₀ •
        (q.map (algebraMap E 𝔸ᶠ[E]) - (q.map (algebraMap E 𝔸ᶠ[E]))ᴴ)) =
      (-((j₀ : E) • (q - qᴴ))).map (algebraMap E 𝔸ᶠ[E]) := by
    ext i k
    simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, map_neg, map_mul, map_sub, algebraMap_star_comm]
  rw [h1, h2]
  simpa [← Prod.zero_eq_mk] using
    D.adelicUnipotent_mem_rationalPoints hj₀ 0 (-((j₀ : E) • (q - qᴴ)))

private theorem adelicLineShift_mul_adelicCenter (u : Matrix n₀ Unit E)
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E])
    (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
    D.adelicLineShift hj u a * D.adelicCenter M = D.adelicCenter M * D.adelicLineShift hj u a := by
  rw [D.adelicLineShift_def hj, D.adelicCenter_eq_adelicUnipotent hj,
    D.adelicUnipotent_mul_adelicUnipotent, D.adelicUnipotent_mul_adelicUnipotent]
  simp [add_comm]

private theorem frame_inv_mul_gram_fst (u v : Matrix n₀ Unit E) :
    ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
        u.map (algebraMap E (InfiniteAdeleRing E)))ᴴ *
      diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) *
      ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
        v.map (algebraMap E (InfiniteAdeleRing E))) =
      (uᴴ * V₀.gram * v).map (algebraMap E (InfiniteAdeleRing E)) := by
  have hgram : ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹)ᴴ *
      diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) *
      (V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ =
      V₀.gram.map (algebraMap E (InfiniteAdeleRing E)) := by
    rw [← V₀.star_mul_gram_mul_fst, Matrix.star_eq_conjTranspose]
    simp [← Matrix.mul_assoc, ← conjTranspose_mul]
  calc ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
          u.map (algebraMap E (InfiniteAdeleRing E)))ᴴ *
        diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) *
        ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
          v.map (algebraMap E (InfiniteAdeleRing E)))
      = (u.map (algebraMap E (InfiniteAdeleRing E)))ᴴ *
          (((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹)ᴴ *
            diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) *
            (V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹) *
          v.map (algebraMap E (InfiniteAdeleRing E)) := by
        simp [conjTranspose_mul, Matrix.mul_assoc]
    _ = (uᴴ * V₀.gram * v).map (algebraMap E (InfiniteAdeleRing E)) := by
        rw [hgram, map_conjTranspose_fst, ← Matrix.map_mul, ← Matrix.map_mul]

private theorem frame_inv_mul_gram_snd (u v : Matrix n₀ Unit E) :
    ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E 𝔸ᶠ[E]))ᴴ * (1 : Matrix n₀ n₀ 𝔸ᶠ[E]) *
      ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * v.map (algebraMap E 𝔸ᶠ[E])) =
      (uᴴ * V₀.gram * v).map (algebraMap E 𝔸ᶠ[E]) := by
  have hgram : ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹)ᴴ * (1 : Matrix n₀ n₀ 𝔸ᶠ[E]) *
      (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ = V₀.gram.map (algebraMap E 𝔸ᶠ[E]) := by
    rw [← V₀.star_mul_gram_mul_snd, Matrix.star_eq_conjTranspose]
    simp [← Matrix.mul_assoc, ← conjTranspose_mul]
  calc ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E 𝔸ᶠ[E]))ᴴ *
        (1 : Matrix n₀ n₀ 𝔸ᶠ[E]) *
        ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * v.map (algebraMap E 𝔸ᶠ[E]))
      = (u.map (algebraMap E 𝔸ᶠ[E]))ᴴ *
          (((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹)ᴴ * (1 : Matrix n₀ n₀ 𝔸ᶠ[E]) *
            (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹) *
          v.map (algebraMap E 𝔸ᶠ[E]) := by
        simp [conjTranspose_mul, Matrix.mul_assoc]
    _ = (uᴴ * V₀.gram * v).map (algebraMap E 𝔸ᶠ[E]) := by
        rw [hgram, map_conjTranspose_snd, ← Matrix.map_mul, ← Matrix.map_mul]

/-- For an isotropic core column `u`, the adelic line shifts `n_u(a)` are additive in `a`. -/
theorem adelicLineShift_add {u : Matrix n₀ Unit E} (hu : uᴴ * V₀.gram * u = 0)
    (a b : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.adelicLineShift hj u (a + b) = D.adelicLineShift hj u a * D.adelicLineShift hj u b := by
  rw [D.adelicLineShift_def hj, D.adelicLineShift_def hj, D.adelicLineShift_def hj,
    D.adelicUnipotent_mul_adelicUnipotent]
  congr 1
  · refine Prod.ext ?_ ?_ <;> simp [Matrix.mul_add]
  · refine Prod.ext ?_ ?_
    · dsimp only
      have h0 : (((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
            u.map (algebraMap E (InfiniteAdeleRing E)) * a.1)ᴴ *
          diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) *
          ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
            u.map (algebraMap E (InfiniteAdeleRing E)) * b.1)) = 0 := by
        calc (((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
              u.map (algebraMap E (InfiniteAdeleRing E)) * a.1)ᴴ *
            diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) *
            ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
              u.map (algebraMap E (InfiniteAdeleRing E)) * b.1))
            = a.1ᴴ * (((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
                u.map (algebraMap E (InfiniteAdeleRing E)))ᴴ *
              diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) *
              ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
                u.map (algebraMap E (InfiniteAdeleRing E)))) * b.1 := by
              simp [conjTranspose_mul, Matrix.mul_assoc]
          _ = 0 := by rw [frame_inv_mul_gram_fst, hu]; simp
      simp only [Prod.fst_zero, add_zero, h0, smul_zero]
    · dsimp only
      have h0 : (((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E 𝔸ᶠ[E]) * a.2)ᴴ *
          ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E 𝔸ᶠ[E]) * b.2)) = 0 := by
        calc (((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E 𝔸ᶠ[E]) * a.2)ᴴ *
            ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E 𝔸ᶠ[E]) * b.2))
            = a.2ᴴ * (((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E 𝔸ᶠ[E]))ᴴ *
              (1 : Matrix n₀ n₀ 𝔸ᶠ[E]) *
              ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E 𝔸ᶠ[E]))) * b.2 := by
              simp [conjTranspose_mul, Matrix.mul_assoc]
          _ = 0 := by rw [frame_inv_mul_gram_snd, hu]; simp
      simp only [Prod.snd_zero, add_zero, h0, smul_zero]

/-- Exchanging adelic line shifts along dual isotropic columns `u`, `v` (`uᴴ J₀ v = 1`)
introduces the central element `z_D (-(bᴴ a))`. -/
theorem adelicLineShift_mul_adelicLineShift {u v : Matrix n₀ Unit E}
    (huv : uᴴ * V₀.gram * v = 1)
    (a b : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.adelicLineShift hj v b * D.adelicLineShift hj u a =
      D.adelicCenter (-(b.1ᴴ * a.1), -(b.2ᴴ * a.2)) *
        (D.adelicLineShift hj u a * D.adelicLineShift hj v b) := by
  have hvu : vᴴ * V₀.gram * u = 1 := by
    simpa [conjTranspose_mul, Matrix.mul_assoc, D.isHermitian_core.eq] using
      congrArg conjTranspose huv
  have hp1 (x y : Matrix n₀ Unit E) (hxy : xᴴ * V₀.gram * y = 1)
      (r s : Matrix Unit p (InfiniteAdeleRing E)) :
      ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
          x.map (algebraMap E (InfiniteAdeleRing E)) * r)ᴴ *
        diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) *
        ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
          y.map (algebraMap E (InfiniteAdeleRing E)) * s) = rᴴ * s := by
    calc ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
          x.map (algebraMap E (InfiniteAdeleRing E)) * r)ᴴ *
        diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) *
        ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
          y.map (algebraMap E (InfiniteAdeleRing E)) * s)
        = rᴴ * (((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
            x.map (algebraMap E (InfiniteAdeleRing E)))ᴴ *
          diagonal (fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) *
          ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ *
            y.map (algebraMap E (InfiniteAdeleRing E)))) * s := by
          simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = rᴴ * s := by rw [frame_inv_mul_gram_fst, hxy]; simp
  have hp2 (x y : Matrix n₀ Unit E) (hxy : xᴴ * V₀.gram * y = 1) (r s : Matrix Unit p 𝔸ᶠ[E]) :
      ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * x.map (algebraMap E 𝔸ᶠ[E]) * r)ᴴ *
        ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * y.map (algebraMap E 𝔸ᶠ[E]) * s) = rᴴ * s := by
    calc ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * x.map (algebraMap E 𝔸ᶠ[E]) * r)ᴴ *
        ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * y.map (algebraMap E 𝔸ᶠ[E]) * s)
        = rᴴ * (((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * x.map (algebraMap E 𝔸ᶠ[E]))ᴴ *
          (1 : Matrix n₀ n₀ 𝔸ᶠ[E]) *
          ((V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * y.map (algebraMap E 𝔸ᶠ[E]))) * s := by
          simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = rᴴ * s := by rw [frame_inv_mul_gram_snd, hxy]; simp
  rw [D.adelicLineShift_def hj, D.adelicLineShift_def hj, D.adelicCenter_eq_adelicUnipotent hj,
    D.adelicUnipotent_mul_adelicUnipotent, D.adelicUnipotent_mul_adelicUnipotent,
    D.adelicUnipotent_mul_adelicUnipotent]
  congr 1
  · refine Prod.ext ?_ ?_ <;> simp [add_comm]
  · refine Prod.ext ?_ ?_
    · dsimp only
      simp only [Prod.fst_zero, conjTranspose_zero, Matrix.zero_mul, smul_zero, zero_add, add_zero]
      rw [hp1 v u hvu b.1 a.1, hp1 u v huv a.1 b.1]
      simp only [conjTranspose_neg, conjTranspose_mul, conjTranspose_conjTranspose,
        sub_neg_eq_add, smul_add, smul_neg, neg_add_rev, neg_neg]
      abel
    · dsimp only
      simp only [Prod.snd_zero, conjTranspose_zero, Matrix.zero_mul, smul_zero, zero_add, add_zero]
      rw [hp2 v u hvu b.2 a.2, hp2 u v huv a.2 b.2]
      simp only [conjTranspose_neg, conjTranspose_mul, conjTranspose_conjTranspose,
        sub_neg_eq_add, smul_add, smul_neg, neg_add_rev, neg_neg]
      abel

/-! ### Transformation laws of `centerCoeff` and `shiftedMean` -/

private theorem centerCoeff_integrand_periodic {T : Matrix p p E}
    {f : adelicUnitaryGroup E s → ℂ} (hf : V.IsAutomorphicFunction f)
    (g : adelicUnitaryGroup E s)
    (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (q : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (hq : q ∈ GlobalNumberFields.principalMatrixProdSubgroup E p p) :
    (GlobalNumberFields.adeleAddChar E
      ((T.map (algebraMap E _) * (M + q).1).trace,
       (T.map (algebraMap E _) * (M + q).2).trace) : ℂ) *
        f (D.adelicCenter (M + q) * g) =
      (GlobalNumberFields.adeleAddChar E
        ((T.map (algebraMap E _) * M.1).trace,
         (T.map (algebraMap E _) * M.2).trace) : ℂ) *
        f (D.adelicCenter M * g) := by
  obtain ⟨r, rfl⟩ := (GlobalNumberFields.mem_principalMatrixProdSubgroup E).mp hq
  let z₁ : 𝔸[E] :=
    ((T.map (algebraMap E (InfiniteAdeleRing E)) *
        (M + (r.map (algebraMap E (InfiniteAdeleRing E)), r.map (algebraMap E 𝔸ᶠ[E]))).1).trace,
      (T.map (algebraMap E 𝔸ᶠ[E]) *
        (M + (r.map (algebraMap E (InfiniteAdeleRing E)), r.map (algebraMap E 𝔸ᶠ[E]))).2).trace)
  let z₂ : 𝔸[E] :=
    ((T.map (algebraMap E (InfiniteAdeleRing E)) * M.1).trace,
      (T.map (algebraMap E 𝔸ᶠ[E]) * M.2).trace)
  have htr : z₁ = z₂ + algebraMap E 𝔸[E] (T * r).trace := by
    refine Prod.ext ?_ ?_
    · simp only [z₁, z₂, Prod.fst_add, Matrix.mul_add, Matrix.trace_add]
      congr 1
      rw [← Matrix.map_mul, ← AddMonoidHom.map_trace]
      rfl
    · simp only [z₁, z₂, Prod.snd_add, Matrix.mul_add, Matrix.trace_add]
      congr 1
      rw [← Matrix.map_mul, ← AddMonoidHom.map_trace]
      rfl
  have hrat : D.adelicCenter (M + (r.map (algebraMap E _), r.map (algebraMap E _))) * g =
      D.adelicCenter (r.map (algebraMap E _), r.map (algebraMap E _)) *
        (D.adelicCenter M * g) := by
    rw [add_comm, D.adelicCenter_add, mul_assoc]
  change (GlobalNumberFields.adeleAddChar E z₁ : ℂ) * _ =
    (GlobalNumberFields.adeleAddChar E z₂ : ℂ) * _
  rw [htr, AddChar.map_add_eq_mul, GlobalNumberFields.adeleAddChar_algebraMap, mul_one, hrat,
    hf.rationalPoint_mul (D.adelicCenter_mem_rationalPoints r)]

/-- Left translation by `z_D(M)` divides `f_{D,T}` by `ψ (tr (T M))`. -/
theorem centerCoeff_adelicCenter_mul {T : Matrix p p E} {f : adelicUnitaryGroup E s → ℂ}
    (hf : V.IsAutomorphicFunction f)
    (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (g : adelicUnitaryGroup E s) :
    (GlobalNumberFields.adeleAddChar E
        ((T.map (algebraMap E _) * M.1).trace, (T.map (algebraMap E _) * M.2).trace) : ℂ) *
        D.centerCoeff T f (D.adelicCenter M * g) =
      D.centerCoeff T f g := by
  let H := GlobalNumberFields.principalMatrixProdSubgroup E p p
  let F : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E] → ℂ := fun N ↦
    (GlobalNumberFields.adeleAddChar E
      ((T.map (algebraMap E _) * N.1).trace, (T.map (algebraMap E _) * N.2).trace) : ℂ) *
      f (D.adelicCenter N * g)
  have hF_per : ∀ N, ∀ q ∈ H, F (N + q) = F N := fun N q hq ↦
    D.centerCoeff_integrand_periodic hf g N q hq
  have hshift : (GlobalNumberFields.adeleAddChar E
      ((T.map (algebraMap E _) * M.1).trace, (T.map (algebraMap E _) * M.2).trace) : ℂ) *
      D.centerCoeff T f (D.adelicCenter M * g) = H.quotientMean (fun N ↦ F (N + M)) := by
    rw [D.centerCoeff_def, ← smul_eq_mul, ← H.quotientMean_smul]
    congr 1 with N
    have htr : (((T.map (algebraMap E (InfiniteAdeleRing E)) * M.1).trace,
          (T.map (algebraMap E 𝔸ᶠ[E]) * M.2).trace) : 𝔸[E]) +
        (((T.map (algebraMap E (InfiniteAdeleRing E)) * N.1).trace,
          (T.map (algebraMap E 𝔸ᶠ[E]) * N.2).trace) : 𝔸[E]) =
        (((T.map (algebraMap E (InfiniteAdeleRing E)) * (N + M).1).trace,
          (T.map (algebraMap E 𝔸ᶠ[E]) * (N + M).2).trace) : 𝔸[E]) := by
      refine Prod.ext ?_ ?_ <;>
        simp [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.trace_add, add_comm]
    simp only [F, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, htr, D.adelicCenter_add]
  rw [hshift, D.centerCoeff_def]
  let : MeasurableSpace (_ ⧸ H) := borel _
  have : BorelSpace (_ ⧸ H) := ⟨rfl⟩
  rw [H.quotientMean_eq_integral_lift (Measure.addHaarMeasure ⊤) (fun N q hq ↦ by
        simpa [add_right_comm] using hF_per (N + M) q hq),
    H.quotientMean_eq_integral_lift (Measure.addHaarMeasure ⊤) hF_per]
  convert MeasureTheory.integral_add_right_eq_self (μ := Measure.addHaarMeasure ⊤)
    (fun q : _ ⧸ H ↦ Quotient.lift F
      (fun a b hab ↦ by
        simpa [add_comm] using (hF_per a _ (QuotientAddGroup.leftRel_apply.mp hab)).symm) q)
    (M : _ ⧸ H) using 2
  ext q
  exact Quotient.inductionOn q fun _ ↦ rfl

/-- Left translation by a rational line shift fixes `f_{D,T}`. -/
theorem centerCoeff_adelicLineShift_rational_mul {T : Matrix p p E}
    {f : adelicUnitaryGroup E s → ℂ} (hf : V.IsAutomorphicFunction f)
    (u : Matrix n₀ Unit E) (r : Matrix Unit p E) (g : adelicUnitaryGroup E s) :
    D.centerCoeff T f
        (D.adelicLineShift hj u (r.map (algebraMap E _), r.map (algebraMap E _)) * g) =
      D.centerCoeff T f g := by
  simp only [D.centerCoeff_def]
  congr 1 with M
  rw [← mul_assoc, ← D.adelicLineShift_mul_adelicCenter hj, mul_assoc,
    hf.rationalPoint_mul (D.adelicLineShift_mem_rationalPoints hj u r)]

/-- Exchanging `n_u(b)` and `n_v(a)` in `f_{D,T}` multiplies by `ψ (tr (T · (-(aᴴ b))))`. -/
theorem centerCoeff_adelicLineShift_mul_adelicLineShift {T : Matrix p p E}
    {f : adelicUnitaryGroup E s → ℂ} (hf : V.IsAutomorphicFunction f)
    {u v : Matrix n₀ Unit E} (huv : uᴴ * V₀.gram * v = 1)
    (a b : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E])
    (g : adelicUnitaryGroup E s) :
    D.centerCoeff T f (D.adelicLineShift hj u b * (D.adelicLineShift hj v a * g)) =
      (GlobalNumberFields.adeleAddChar E
          ((T.map (algebraMap E _) * -(a.1ᴴ * b.1)).trace,
           (T.map (algebraMap E _) * -(a.2ᴴ * b.2)).trace) : ℂ) *
        D.centerCoeff T f (D.adelicLineShift hj v a * (D.adelicLineShift hj u b * g)) := by
  rw [← mul_assoc (D.adelicLineShift hj v a),
    D.adelicLineShift_mul_adelicLineShift hj huv b a, mul_assoc, mul_assoc]
  exact (D.centerCoeff_adelicCenter_mul hf (-(a.1ᴴ * b.1), -(a.2ᴴ * b.2)) _).symm

private theorem continuous_centerCoeff_adelicLineShift {T : Matrix p p E}
    {f : adelicUnitaryGroup E s → ℂ} (hf : V.IsAutomorphicFunction f)
    (u : Matrix n₀ Unit E) (g : adelicUnitaryGroup E s) :
    Continuous fun y : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E] ↦
      D.centerCoeff T f (D.adelicLineShift hj u y * g) := by
  let H := GlobalNumberFields.principalMatrixProdSubgroup E p p
  let : MeasurableSpace (_ ⧸ H) := borel _
  have : BorelSpace (_ ⧸ H) := ⟨rfl⟩
  let X := Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]
  have : LocallyCompactSpace X := by
    have : LocallyCompactSpace (Matrix Unit p (InfiniteAdeleRing E)) :=
      Pi.locallyCompactSpace_of_finite
    have : LocallyCompactSpace (Matrix Unit p 𝔸ᶠ[E]) := Pi.locallyCompactSpace_of_finite
    exact Prod.locallyCompactSpace _ _
  have : FirstCountableTopology X := by
    have : SecondCountableTopology (Matrix Unit p (InfiniteAdeleRing E)) :=
      inferInstanceAs (SecondCountableTopology (Unit → p → InfiniteAdeleRing E))
    have : SecondCountableTopology (Matrix Unit p 𝔸ᶠ[E]) :=
      inferInstanceAs (SecondCountableTopology (Unit → p → 𝔸ᶠ[E]))
    have : SecondCountableTopology X := inferInstance
    exact inferInstance
  have hshift_cont : Continuous (fun y : X ↦ D.adelicLineShift hj u y) := by
    have hdef : (fun y : X ↦ D.adelicLineShift hj u y) = fun y ↦
        D.adelicUnipotent hj
          ((V₀.frame.1 : Matrix n₀ n₀ (InfiniteAdeleRing E))⁻¹ * u.map (algebraMap E _) * y.1,
            (V₀.frame.2 : Matrix n₀ n₀ 𝔸ᶠ[E])⁻¹ * u.map (algebraMap E _) * y.2) 0 :=
      funext (D.adelicLineShift_def hj u)
    rw [hdef]
    refine (D.continuous_adelicUnipotent hj).comp (Continuous.prodMk ?_ continuous_const)
    exact (continuous_const.matrix_mul continuous_fst).prodMk
      (continuous_const.matrix_mul continuous_snd)
  let G : X × (_ ⧸ H) → ℂ := fun z ↦
    Quotient.lift
      (fun M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E] ↦
        (GlobalNumberFields.adeleAddChar E
          ((T.map (algebraMap E _) * M.1).trace, (T.map (algebraMap E _) * M.2).trace) : ℂ) *
          f (D.adelicCenter M * (D.adelicLineShift hj u z.1 * g)))
      (fun a b hab ↦ by
        simpa [add_comm] using
          (D.centerCoeff_integrand_periodic hf (D.adelicLineShift hj u z.1 * g) a _
            (QuotientAddGroup.leftRel_apply.mp hab)).symm)
      z.2
  have hG_cont : Continuous G := by
    have hq : IsOpenQuotientMap (Prod.map (id : X → X)
        (QuotientAddGroup.mk :
          Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E] → _ ⧸ H)) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    refine hq.isQuotientMap.continuous_iff.mpr ?_
    change Continuous fun z : X × (Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) ↦
      (GlobalNumberFields.adeleAddChar E
        ((T.map (algebraMap E _) * z.2.1).trace, (T.map (algebraMap E _) * z.2.2).trace) : ℂ) *
        f (D.adelicCenter z.2 * (D.adelicLineShift hj u z.1 * g))
    refine (continuous_subtypeVal.comp (GlobalNumberFields.continuous_adeleAddChar.comp ?_)).mul
      (hf.continuous.comp ((D.continuous_adelicCenter.comp continuous_snd).mul
        ((hshift_cont.comp continuous_fst).mul continuous_const)))
    exact (((continuous_const.matrix_mul (continuous_fst.comp continuous_snd)).matrix_trace).prodMk
      ((continuous_const.matrix_mul (continuous_snd.comp continuous_snd)).matrix_trace))
  have hfun : (fun y : X ↦ D.centerCoeff T f (D.adelicLineShift hj u y * g)) =
      fun y ↦ ∫ q, G (y, q) ∂(Measure.addHaarMeasure ⊤) := by
    funext y
    rw [D.centerCoeff_def,
      H.quotientMean_eq_integral_lift (Measure.addHaarMeasure ⊤)
        (D.centerCoeff_integrand_periodic hf (D.adelicLineShift hj u y * g))]
  rw [hfun]
  exact (continuous_parametric_integral_of_continuous hG_cont isCompact_univ).congr fun _ ↦
    MeasureTheory.setIntegral_univ

/-- For a rational row `r ∈ M_{1 × p}(E)`, `φ⁺_g(r + a)` is the Fourier coefficient at
`-(T * rᴴ)` of `b ↦ f_{D,T}(n_u(b) n_v(a) g)`. -/
theorem shiftedMean_rat_add {T : Matrix p p E} {f : adelicUnitaryGroup E s → ℂ}
    (hf : V.IsAutomorphicFunction f) {u v : Matrix n₀ Unit E}
    (hv : vᴴ * V₀.gram * v = 0) (huv : uᴴ * V₀.gram * v = 1)
    (r : Matrix Unit p E)
    (a : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E])
    (g : adelicUnitaryGroup E s) :
    D.shiftedMean hj u v T f g ((r.map (algebraMap E _), r.map (algebraMap E _)) + a) =
      (GlobalNumberFields.principalMatrixProdSubgroup E Unit p).quotientMean fun b ↦
        (GlobalNumberFields.adeleAddChar E
          (((-(T * rᴴ)).map (algebraMap E (InfiniteAdeleRing E)) * b.1).trace,
           ((-(T * rᴴ)).map (algebraMap E 𝔸ᶠ[E]) * b.2).trace) : ℂ) *
          D.centerCoeff T f (D.adelicLineShift hj u b * (D.adelicLineShift hj v a * g)) := by
  have h1 (b : Matrix Unit p (InfiniteAdeleRing E)) :
      T.map (algebraMap E (InfiniteAdeleRing E)) *
          -((r.map (algebraMap E (InfiniteAdeleRing E)))ᴴ * b) =
        (-(T * rᴴ)).map (algebraMap E (InfiniteAdeleRing E)) * b := by
    rw [Matrix.mul_neg, map_conjTranspose_fst, Matrix.map_neg _ (map_neg _), Matrix.neg_mul,
      ← Matrix.mul_assoc, ← Matrix.map_mul]
  have h2 (b : Matrix Unit p 𝔸ᶠ[E]) :
      T.map (algebraMap E 𝔸ᶠ[E]) * -((r.map (algebraMap E 𝔸ᶠ[E]))ᴴ * b) =
        (-(T * rᴴ)).map (algebraMap E 𝔸ᶠ[E]) * b := by
    rw [Matrix.mul_neg, map_conjTranspose_snd, Matrix.map_neg _ (map_neg _), Matrix.neg_mul,
      ← Matrix.mul_assoc, ← Matrix.map_mul]
  simp only [shiftedMean_def, partialMean_def, D.adelicLineShift_add hj hv, mul_assoc]
  congr 1 with b
  rw [D.centerCoeff_adelicLineShift_mul_adelicLineShift hj hf huv
    (r.map (algebraMap E _), r.map (algebraMap E _)) b,
    D.centerCoeff_adelicLineShift_rational_mul hj hf v r, h1, h2]

/-! ### Laws of the partial means -/

/-- **Proportionality of shifted means passes to Fourier coefficients**: if `det T ≠ 0` and
`φ⁺_{g'} = c • φ⁺_g`, then `f_{D,T}(n_u(b) n_v(a) g') = c * f_{D,T}(n_u(b) n_v(a) g)` for all
adelic rows `a`, `b`. -/
theorem centerCoeff_eq_mul_of_shiftedMean_eq_smul {T : Matrix p p E}
    {f : adelicUnitaryGroup E s → ℂ} (hf : V.IsAutomorphicFunction f) (hT : T.det ≠ 0)
    {u v : Matrix n₀ Unit E} (hu : uᴴ * V₀.gram * u = 0) (hv : vᴴ * V₀.gram * v = 0)
    (huv : uᴴ * V₀.gram * v = 1) {g g' : adelicUnitaryGroup E s} {c : ℂ}
    (h_eq : D.shiftedMean hj u v T f g' = c • D.shiftedMean hj u v T f g)
    (a b : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
    D.centerCoeff T f (D.adelicLineShift hj u b * (D.adelicLineShift hj v a * g')) =
      c * D.centerCoeff T f (D.adelicLineShift hj u b * (D.adelicLineShift hj v a * g)) := by
  let F (x : adelicUnitaryGroup E s)
      (y : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) : ℂ :=
    D.centerCoeff T f (D.adelicLineShift hj u y * (D.adelicLineShift hj v a * x))
  have hF_cont (x : adelicUnitaryGroup E s) : Continuous (F x) :=
    D.continuous_centerCoeff_adelicLineShift hj hf u (D.adelicLineShift hj v a * x)
  have hF_per (x : adelicUnitaryGroup E s) :
      ∀ y, ∀ q ∈ GlobalNumberFields.principalMatrixProdSubgroup E Unit p, F x (y + q) = F x y := by
    intro y q hq
    obtain ⟨r, rfl⟩ := (GlobalNumberFields.mem_principalMatrixProdSubgroup E).mp hq
    simp only [F, add_comm y, D.adelicLineShift_add hj hu, mul_assoc]
    exact D.centerCoeff_adelicLineShift_rational_mul hj hf u r _
  have hzero : (fun y ↦ F g' y - c * F g y) = 0 := by
    refine GlobalNumberFields.eq_zero_of_forall_quotientMean_adeleAddChar_mul_eq_zero
      ((hF_cont g').sub ((hF_cont g).const_mul c))
      (fun y q hq ↦ by simp [hF_per g' y q hq, hF_per g y q hq]) fun R ↦ ?_
    obtain ⟨r, rfl⟩ : ∃ r : Matrix Unit p E, -(T * rᴴ) = R :=
      ⟨-(T⁻¹ * R)ᴴ, by simp [hT, ← Matrix.mul_assoc]⟩
    let : MeasurableSpace ((Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) ⧸
        GlobalNumberFields.principalMatrixProdSubgroup E Unit p) := borel _
    have : BorelSpace ((Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) ⧸
        GlobalNumberFields.principalMatrixProdSubgroup E Unit p) := ⟨rfl⟩
    let χ : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E] → ℂ := fun y ↦
      (GlobalNumberFields.adeleAddChar E
        (((-(T * rᴴ)).map (algebraMap E _) * y.1).trace,
         ((-(T * rᴴ)).map (algebraMap E _) * y.2).trace) : ℂ)
    have hχ_per : ∀ y, ∀ q ∈ GlobalNumberFields.principalMatrixProdSubgroup E Unit p,
        χ (y + q) = χ y := fun y q hq ↦ by
      have hmk : ((y + q : Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) :
          (Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) ⧸
            GlobalNumberFields.principalMatrixProdSubgroup E Unit p) = (y : _) :=
        QuotientAddGroup.mk_add_of_mem y hq
      have h := congrArg
        (fun z ↦ (GlobalNumberFields.adeleMatrixProdQuotientChar (-(T * rᴴ)) z : ℂ)) hmk
      rw [GlobalNumberFields.adeleMatrixProdQuotientChar_mk,
        GlobalNumberFields.adeleMatrixProdQuotientChar_mk] at h
      exact h
    have hχ_cont : Continuous χ := continuous_subtypeVal.comp
      (GlobalNumberFields.continuous_adeleAddChar.comp
        (((continuous_const.matrix_mul continuous_fst).matrix_trace).prodMk
          ((continuous_const.matrix_mul continuous_snd).matrix_trace)))
    have hint (x : adelicUnitaryGroup E s) :
        Integrable (fun q : (Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) ⧸
          GlobalNumberFields.principalMatrixProdSubgroup E Unit p ↦ χ q.out * F x q.out)
          (Measure.addHaarMeasure ⊤) := by
      let g_lift : ((Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) ⧸
          GlobalNumberFields.principalMatrixProdSubgroup E Unit p) → ℂ :=
        Quotient.lift (fun y ↦ χ y * F x y) (fun y₁ y₂ h ↦ by
          have h' := QuotientAddGroup.leftRel_apply.mp h
          simpa [add_comm] using congrArg₂ (· * ·) (hχ_per y₁ _ h').symm (hF_per x y₁ _ h').symm)
      have hg_cont : Continuous g_lift :=
        (continuous_coinduced_dom (f := fun y : Matrix Unit p (InfiniteAdeleRing E) ×
          Matrix Unit p 𝔸ᶠ[E] ↦ (y : _ ⧸
            GlobalNumberFields.principalMatrixProdSubgroup E Unit p))).mpr
          (hχ_cont.mul (hF_cont x))
      have heq : (fun q : (Matrix Unit p (InfiniteAdeleRing E) × Matrix Unit p 𝔸ᶠ[E]) ⧸
          GlobalNumberFields.principalMatrixProdSubgroup E Unit p ↦ χ q.out * F x q.out) =
          g_lift := by
        funext q
        induction q using QuotientAddGroup.induction_on with | H y =>
        obtain ⟨q', hq'⟩ := QuotientAddGroup.mk_out_eq_add
          (GlobalNumberFields.principalMatrixProdSubgroup E Unit p) y
        rw [hq', hχ_per y q' q'.property, hF_per x y q' q'.property]
        rfl
      rw [heq]
      exact hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g_lift)
    have hsub : (fun y ↦ χ y • (F g' y - c * F g y)) =
        (fun y ↦ χ y * F g' y) - (c • fun y ↦ χ y * F g y) := by
      funext y
      simp [smul_eq_mul, mul_sub, mul_left_comm]
    calc (GlobalNumberFields.principalMatrixProdSubgroup E Unit p).quotientMean
            (fun y ↦ χ y • (F g' y - c * F g y))
        = (GlobalNumberFields.principalMatrixProdSubgroup E Unit p).quotientMean
            (fun y ↦ χ y * F g' y) -
          c * (GlobalNumberFields.principalMatrixProdSubgroup E Unit p).quotientMean
            (fun y ↦ χ y * F g y) := by
          rw [hsub,
            (GlobalNumberFields.principalMatrixProdSubgroup E Unit p).quotientMean_sub
              (Measure.addHaarMeasure ⊤) (hint g') ((hint g).smul c),
            (GlobalNumberFields.principalMatrixProdSubgroup E Unit p).quotientMean_smul,
            smul_eq_mul]
      _ = D.shiftedMean hj u v T f g'
              ((r.map (algebraMap E _), r.map (algebraMap E _)) + a) -
            c * D.shiftedMean hj u v T f g
              ((r.map (algebraMap E _), r.map (algebraMap E _)) + a) := by
          rw [D.shiftedMean_rat_add hj hf hv huv r a g',
            D.shiftedMean_rat_add hj hf hv huv r a g]
      _ = 0 := by simp [h_eq]
  exact sub_eq_zero.mp (congrFun hzero b)

/-- **Proportionality of shifted means passes to the swapped shifted mean**: if `det T ≠ 0` and
`φ⁺_{g'} = c • φ⁺_g`, then `φ⁻_{g'} = c • φ⁻_g`. -/
theorem shiftedMean_swap_eq_smul {T : Matrix p p E} {f : adelicUnitaryGroup E s → ℂ}
    (hf : V.IsAutomorphicFunction f) (hT : T.det ≠ 0) {u v : Matrix n₀ Unit E}
    (hu : uᴴ * V₀.gram * u = 0) (hv : vᴴ * V₀.gram * v = 0) (huv : uᴴ * V₀.gram * v = 1)
    {g g' : adelicUnitaryGroup E s} {c : ℂ}
    (h_eq : D.shiftedMean hj u v T f g' = c • D.shiftedMean hj u v T f g) :
    D.shiftedMean hj v u T f g' = c • D.shiftedMean hj v u T f g := by
  have hvu : vᴴ * V₀.gram * u = 1 := by
    simpa [conjTranspose_mul, Matrix.mul_assoc, D.isHermitian_core.eq] using
      congrArg conjTranspose huv
  funext b
  rw [Pi.smul_apply, shiftedMean_def, shiftedMean_def, partialMean_def, partialMean_def,
    ← AddSubgroup.quotientMean_smul]
  congr 1 with a
  rw [Pi.smul_apply, smul_eq_mul,
    D.centerCoeff_adelicLineShift_mul_adelicLineShift hj hf hvu b a g',
    D.centerCoeff_adelicLineShift_mul_adelicLineShift hj hf hvu b a g,
    D.centerCoeff_eq_mul_of_shiftedMean_eq_smul hj hf hT hu hv huv h_eq a b, mul_left_comm]

/-- If `det T ≠ 0` and `φ⁺_g = 0`, then `f_{D,T}(g) = 0`. -/
theorem centerCoeff_eq_zero_of_shiftedMean_eq_zero {T : Matrix p p E}
    {f : adelicUnitaryGroup E s → ℂ} (hf : V.IsAutomorphicFunction f) (hT : T.det ≠ 0)
    {u v : Matrix n₀ Unit E} (hu : uᴴ * V₀.gram * u = 0) (hv : vᴴ * V₀.gram * v = 0)
    (huv : uᴴ * V₀.gram * v = 1) {g : adelicUnitaryGroup E s}
    (h_zero : D.shiftedMean hj u v T f g = 0) :
    D.centerCoeff T f g = 0 := by
  simpa using D.centerCoeff_eq_mul_of_shiftedMean_eq_smul (c := 0) (g := g) hj hf hT hu hv huv
    (by simp [h_zero]) 0 0

/-- If `det T ≠ 0` and `φ⁺_g = 0`, then `φ⁻_g = 0`. -/
theorem shiftedMean_swap_eq_zero {T : Matrix p p E} {f : adelicUnitaryGroup E s → ℂ}
    (hf : V.IsAutomorphicFunction f) (hT : T.det ≠ 0) {u v : Matrix n₀ Unit E}
    (hu : uᴴ * V₀.gram * u = 0) (hv : vᴴ * V₀.gram * v = 0) (huv : uᴴ * V₀.gram * v = 1)
    {g : adelicUnitaryGroup E s} (h_zero : D.shiftedMean hj u v T f g = 0) :
    D.shiftedMean hj v u T f g = 0 := by
  simpa using D.shiftedMean_swap_eq_smul (c := 0) (g := g) hj hf hT hu hv huv (by simp [h_zero])

end TauCeti.IsotropicSplitting
