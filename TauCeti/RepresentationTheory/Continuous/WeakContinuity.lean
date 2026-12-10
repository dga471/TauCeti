/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Topology.Algebra.Module.DualContinuity

/-!
# Joint continuity of finite-dimensional representations from linear functionals

Let `ρ` be a representation of a topological monoid `G` on a finite-dimensional vector space `V`
over a complete nontrivially normed field `F`, with `V` Hausdorff. If every matrix coefficient
`g ↦ l (ρ g v)`, for `v : V` and `l : V →ₗ[F] F`, is continuous, then the action
`(g, v) ↦ ρ g v` is jointly continuous. The linear forms may also be tested after an inducing
linear map `ι : F →ₗ[F] E`, for instance with values in an algebraic closure of a `p`-adic field.
Joint continuity is then pulled back along continuous monoid homomorphisms, for instance from a
group to a subgroup identified with another topological group by an inducing isomorphism.

Continuity of each orbit map `g ↦ ρ g v` from continuity of its matrix coefficients is the case
`μ = id` of `LinearMap.continuous_comp_of_forall_dual`.

## Main results

* `Representation.continuous_action_of_forall_linearMap`,
  `Representation.continuous_action_iff_forall_linearMap`: the action is jointly continuous
  exactly when all matrix coefficients are continuous.
* `Representation.continuous_action_of_forall_linearMap_of_isInducing`: the same with linear maps
  `V →ₗ[F] E` tested after an inducing `ι : F →ₗ[F] E`.
* `Representation.continuous_action_comp`: joint continuity pulls back along a continuous monoid
  homomorphism; `Representation.continuous_action_comp_symm_of_isInducing` is the case of a
  submonoid `D` and an inducing isomorphism `e : D ≃* H`.

## Provenance

Adapted from TauCetiProject/TauCeti#54563 by weiwensangsang.
-/

public section

namespace Representation

section Comp

variable {F G H V : Type*} [CommSemiring F] [Monoid G] [Monoid H] [TopologicalSpace G]
  [TopologicalSpace H] [AddCommMonoid V] [Module F V] [TopologicalSpace V]

/-- **Joint continuity pulls back along a continuous monoid homomorphism.** If the action of `ρ`
is jointly continuous and `φ : H →* G` is continuous, the action of `ρ.comp φ` is jointly
continuous. -/
theorem continuous_action_comp (ρ : Representation F G V)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) {φ : H →* G} (hφ : Continuous φ) :
    Continuous fun p : H × V ↦ ρ.comp φ p.1 p.2 :=
  hρ.comp (hφ.prodMap continuous_id)

/-- If the action of `ρ` is jointly continuous, `D ≤ G` is a submonoid and `e : D ≃* H` is
inducing, then the action of `(ρ.comp D.subtype).comp e.symm.toMonoidHom` on `H` is jointly
continuous. -/
theorem continuous_action_comp_symm_of_isInducing (ρ : Representation F G V)
    (hρ : Continuous fun p : G × V ↦ ρ p.1 p.2) {D : Submonoid G} (e : D ≃* H)
    (he : Topology.IsInducing e) :
    Continuous fun p : H × V ↦ (ρ.comp D.subtype).comp e.symm.toMonoidHom p.1 p.2 := by
  -- An inducing bijection has continuous inverse.
  have hsymm : Continuous e.symm :=
    he.continuous_iff.2 (by simpa only [Function.comp_def, MulEquiv.apply_symm_apply] using
      continuous_id')
  rw [MonoidHom.comp_assoc]
  exact ρ.continuous_action_comp hρ (continuous_subtypeVal.comp hsymm)

end Comp

section CompleteNormed

variable {F G V : Type*} [NontriviallyNormedField F] [CompleteSpace F] [Monoid G]
  [TopologicalSpace G] [AddCommGroup V] [Module F V] [TopologicalSpace V] [T2Space V]
  [IsTopologicalAddGroup V] [ContinuousSMul F V] [FiniteDimensional F V]

/-- **Joint continuity from matrix coefficients.** If `g ↦ l (ρ g v)` is continuous for every
`v : V` and every linear functional `l : V →ₗ[F] F`, the action `(g, v) ↦ ρ g v` is jointly
continuous. -/
theorem continuous_action_of_forall_linearMap (ρ : Representation F G V)
    (h : ∀ (v : V) (l : V →ₗ[F] F), Continuous fun g : G ↦ l (ρ g v)) :
    Continuous fun p : G × V ↦ ρ p.1 p.2 := by
  let b := Module.finBasis F V
  -- Expand `v` in the basis `b`: `ρ g v = ∑ i, b.coord i v • ρ g (b i)`.
  have hsum (p : G × V) : ρ p.1 p.2 = ∑ i, b.coord i p.2 • ρ p.1 (b i) := by
    conv_lhs => rw [← b.sum_equivFun p.2]
    simp only [map_sum, map_smul, Module.Basis.equivFun_apply, Module.Basis.coord_apply]
  simp only [hsum]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  -- Each orbit map is continuous through its matrix coefficients.
  have horbit : Continuous fun g : G ↦ ρ g (b i) :=
    LinearMap.id.continuous_comp_of_forall_dual (fun w ↦ continuous_id.smul continuous_const)
      (h (b i))
  exact ((LinearMap.continuous_of_finiteDimensional (b.coord i)).comp continuous_snd).smul
    (horbit.comp continuous_fst)

/-- **Joint continuity is equivalent to continuity of the matrix coefficients.** -/
theorem continuous_action_iff_forall_linearMap (ρ : Representation F G V) :
    Continuous (fun p : G × V ↦ ρ p.1 p.2) ↔
      ∀ (v : V) (l : V →ₗ[F] F), Continuous fun g : G ↦ l (ρ g v) :=
  ⟨fun h _ l ↦ (LinearMap.continuous_of_finiteDimensional l).comp
      (h.comp (continuous_id.prodMk continuous_const)),
    ρ.continuous_action_of_forall_linearMap⟩

/-- **Joint continuity from matrix coefficients with values in `E`.** If `ι : F →ₗ[F] E` is
inducing and `g ↦ l (ρ g v)` is continuous for every `v : V` and every linear map
`l : V →ₗ[F] E`, the action `(g, v) ↦ ρ g v` is jointly continuous. -/
theorem continuous_action_of_forall_linearMap_of_isInducing {E : Type*} [AddCommGroup E]
    [Module F E] [TopologicalSpace E] {ι : F →ₗ[F] E} (hι : Topology.IsInducing ι)
    (ρ : Representation F G V)
    (h : ∀ (v : V) (l : V →ₗ[F] E), Continuous fun g : G ↦ l (ρ g v)) :
    Continuous fun p : G × V ↦ ρ p.1 p.2 :=
  ρ.continuous_action_of_forall_linearMap fun v l ↦ hι.continuous_iff.2 (h v (ι.comp l))

end CompleteNormed

end Representation
