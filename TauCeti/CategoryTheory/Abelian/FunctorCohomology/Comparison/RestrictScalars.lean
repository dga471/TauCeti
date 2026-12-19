/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.TestRing
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.UniversalPoints

/-!
# Universal points of restriction of scalars of test algebras

Let `A` be a commutative ring and `B` a test `A`-algebra. Restriction of scalars along
`algebraMap A B` is a functor `φ : TestRingOver B ⥤ TestRingOver A`, and on test `B`-algebras `D`
the structure maps `B → D` form a point of `Hom_A(B, -) ∘ φ`. We show that this point has
universal points (`CategoryTheory.Functor.HasUniversalPoints`) for every comparison `β` of
coefficients that is an isomorphism, in particular for `β = 𝟙 (φ ⋙ F)`: over an `A`-algebra map
`y : B → C`, the universal point is `C` itself, made a `B`-algebra by `y`. So restricting along
`φ` and pulling back along the structure point compares the cohomology of `Hom_A(B, -)` on test
`A`-algebras with the cohomology of the point on test `B`-algebras
(`CategoryTheory.Functor.HasUniversalPoints.isExtComparisonBijective`).

For `B` an algebraically closed field over a valuation ring `A`, this reduces the projective line
formula over `A` to algebraically closed fields over `A` (CohomologyOfFunctorsOnTestRings §5.5).

## Main definitions and results

* `TauCeti.TestRingOver.structurePoint`: the point of `Hom_A(B, -) ∘ φ` on test `B`-algebras given
  by the structure maps.
* `TauCeti.TestRingOver.isUniversalPoint_structurePoint`: over `y : B → C`, the `B`-algebra `C`
  is a universal point.
* `TauCeti.TestRingOver.hasUniversalPoints_structurePoint`: the structure point has universal
  points for every isomorphism of coefficients `β`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProjectiveLine/ConstantLineFormula.lean` (`New.Variety.TestOver.structurePt`,
`New.Variety.hasUniversalPoints_structurePt`), generalized from an algebraically closed field `k`
over `A` and the locally constant `ℤ/ℓ` coefficients to an arbitrary test `A`-algebra `B` and an
arbitrary isomorphism of coefficients.
-/

public section

open CategoryTheory Opposite

universe w v u

namespace TauCeti.TestRingOver

variable (A : Type u) [CommRing A] (B : Type v) [CommRing B] [Algebra A B] [IsTestRing B]

/-- On test `B`-algebras `D`, the point of `Hom_A(B, -)`, restricted along restriction of scalars,
given by the structure map `B → D`. -/
noncomputable def structurePoint :
    (Functor.const (TestRingOver.{v} B)).obj PUnit.{max u (v + 1) w + 1} ⟶
      restrictScalars (algebraMap A B) ⋙ coyoneda.obj (op (ofAlg A B)) ⋙
        uliftFunctor.{max u (v + 1) w} where
  app D := TypeCat.ofHom fun _ ↦ ULift.up (structureHom A B D)
  naturality _ _ g := by
    ext
    exact congrArg ULift.up (structureHom_comp g).symm

/-- The structure point at a test `B`-algebra `D` is the structure map `B → D`. -/
theorem structurePoint_app (D : TestRingOver.{v} B) (x : PUnit) :
    (structurePoint.{w} A B).app D x = ULift.up (structureHom A B D) :=
  (rfl)

variable {A B}

/-- Over an `A`-algebra map `y : B → C`, the test `B`-algebra `ofHom C y` (that is, `C` made a
`B`-algebra by `y`), with the identity of `C`, is a universal point of the structure point, for
every isomorphism of coefficients `β`. -/
theorem isUniversalPoint_structurePoint
    {F : TestRingOver.{v} A ⥤ AddCommGrpCat.{max u (v + 1) w}}
    {F' : TestRingOver.{v} B ⥤ AddCommGrpCat.{max u (v + 1) w}}
    (β : restrictScalars (algebraMap A B) ⋙ F ⟶ F') [IsIso β] (C : TestRingOver.{v} A)
    (y : ofAlg A B ⟶ C) :
    Functor.IsUniversalPoint (restrictScalars (algebraMap A B)) β (structurePoint.{w} A B)
      (ULift.up y) PUnit.unit (isoRestrictScalars C y).hom where
  apply_eq_map := (structurePoint_app A B _ _).trans (congrArg ULift.up (by simp))
  existsUnique_hom D _ f hz := by
    obtain ⟨g, hg, hg'⟩ := existsUnique_factor_restrictScalars C y D f
      (by simpa using (congrArg ULift.down ((structurePoint_app A B D _).symm.trans hz)).symm)
    exact ⟨g, ⟨rfl, hg⟩, fun g' h ↦ hg' g' h.2⟩
  coeff_bijective :=
    ((forget AddCommGrpCat).mapIso
        (F.mapIso (isoRestrictScalars C y) ≪≫ asIso (β.app (ofHom C y)))).toEquiv.bijective

/-- The structure point has universal points for every isomorphism of coefficients `β`: restricting
along restriction of scalars and pulling back along the structure point compares the cohomology of
`Hom_A(B, -)` on test `A`-algebras with that of the point on test `B`-algebras
(`CategoryTheory.Functor.HasUniversalPoints.isExtComparisonBijective`). -/
theorem hasUniversalPoints_structurePoint
    {F : TestRingOver.{v} A ⥤ AddCommGrpCat.{max u (v + 1) w}}
    {F' : TestRingOver.{v} B ⥤ AddCommGrpCat.{max u (v + 1) w}}
    (β : restrictScalars (algebraMap A B) ⋙ F ⟶ F') [IsIso β] :
    Functor.HasUniversalPoints (restrictScalars (algebraMap A B)) β (structurePoint.{w} A B) :=
  (Functor.hasUniversalPoints_iff _ _ _).mpr fun C y ↦
    ⟨_, _, _, isUniversalPoint_structurePoint β C y.down⟩

end TauCeti.TestRingOver
