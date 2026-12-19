/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.FieldTheory.Kummer.Character
public import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# Kummer characters with values in `ℤ/n`

Let `Ω` be an algebraically closed field over `K`, and suppose that every `K`-automorphism of `Ω`
fixes the `n`-th roots of unity of `Ω`, for some `n ≠ 0`. For a unit `x` of `Ω` fixed by every
`K`-automorphism and an `n`-th root `a` of `x`, each `σ` moves `a` by an `n`-th root of unity
`σ a / a`, which does not depend on the choice of `a` and is multiplicative in `σ`. Reading it in
`ℤ/n` through a primitive `n`-th root of unity `ζ` gives the *Kummer character*
`κ(x) : Gal(Ω/K) → ℤ/n`, with `ζ ^ κ(x)(σ) = σ a / a`, and `κ` is a homomorphism in `x`.

Unlike `MonoidHom.kummerCharacter`, which takes values in the roots of unity of a base ring
integrally closed in the field, here the roots of unity live in `Ω` and are only assumed fixed.

## Main definitions

* `TauCeti.kummerRatio`: `σ ↦ σ α / α` as a homomorphism to `rootsOfUnity n Ω`.
* `TauCeti.kummerChar`: the Kummer character `κ`, a homomorphism from the units fixed by
  `Gal(Ω/K)` (`FixedPoints.subgroup`) to the homomorphisms `Gal(Ω/K) →* Multiplicative (ZMod n)`.

## Main results

* `TauCeti.kummerRatio_eq_of_pow_eq`: two `n`-th roots of the same element give the same ratio.
* `TauCeti.pow_val_kummerChar`: `ζ ^ κ(x)(σ) = σ a / a` whenever `a ^ n = x`.

## Provenance

The statement follows the first half of `New.exists_kummer_chars` (with `New.kummerChar` and
`New.rootPowHom_kummerChar`) in `src/Lib/ClassField/Global/ExistenceTheorem.lean` of the folder
`grh` of https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207 (Apache 2.0, Copyright 2026 Anthropic, PBC). The
construction here is new.
-/

public section

namespace TauCeti

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- A unit fixed by the action of the `K`-automorphisms is fixed by each of them, read in `Ω`. -/
theorem apply_coe_fixedPoints (x : FixedPoints.subgroup (Ω ≃ₐ[K] Ω) Ωˣ) (σ : Ω ≃ₐ[K] Ω) :
    σ ((x : Ωˣ) : Ω) = (x : Ωˣ) :=
  congrArg Units.val (x.property σ :)

variable {n : ℕ} [NeZero n]
  (hμ : ∀ (σ : Ω ≃ₐ[K] Ω) (ε : rootsOfUnity n Ω), σ ((ε : Ωˣ) : Ω) = (ε : Ωˣ))

/-- **The Kummer ratio** `σ ↦ σ α / α` of a unit `α` whose `n`-th power is fixed, as a
homomorphism to the `n`-th roots of unity of `Ω`; it is multiplicative in `σ` because every
`K`-automorphism fixes the `n`-th roots of unity. -/
noncomputable def kummerRatio (α : Ωˣ) (hα : ∀ σ : Ω ≃ₐ[K] Ω, σ ((α : Ω) ^ n) = (α : Ω) ^ n) :
    (Ω ≃ₐ[K] Ω) →* rootsOfUnity n Ω where
  toFun σ := rootsOfUnity.mkOfPowEq (σ α / α) (apply_div_pow_eq_one α.ne_zero (hα σ))
  map_one' := by
    ext
    simp
  map_mul' σ τ := by
    ext
    have hτ := hμ σ (rootsOfUnity.mkOfPowEq (τ α / α) (apply_div_pow_eq_one α.ne_zero (hα τ)))
    simp only [rootsOfUnity.coe_mkOfPowEq, Subgroup.coe_mul, Units.val_mul,
      AlgEquiv.mul_apply] at hτ ⊢
    calc σ (τ α) / α = σ (τ α / α * α) / α := by rw [div_mul_cancel₀ _ α.ne_zero]
      _ = τ α / α * σ α / α := by rw [map_mul, hτ]
      _ = σ α / α * (τ α / α) := by ring

variable {hμ}

@[simp]
theorem coe_kummerRatio_apply {α : Ωˣ} (hα : ∀ σ : Ω ≃ₐ[K] Ω, σ ((α : Ω) ^ n) = (α : Ω) ^ n)
    (σ : Ω ≃ₐ[K] Ω) : ((kummerRatio hμ α hα σ : Ωˣ) : Ω) = σ α / α :=
  rootsOfUnity.coe_mkOfPowEq _

/-- **The Kummer ratio does not depend on the root**: two units with the same `n`-th power differ
by an `n`-th root of unity, which every `σ` fixes. -/
theorem kummerRatio_eq_of_pow_eq {α β : Ωˣ}
    (hα : ∀ σ : Ω ≃ₐ[K] Ω, σ ((α : Ω) ^ n) = (α : Ω) ^ n)
    (hβ : ∀ σ : Ω ≃ₐ[K] Ω, σ ((β : Ω) ^ n) = (β : Ω) ^ n) (h : (α : Ω) ^ n = (β : Ω) ^ n) :
    kummerRatio hμ α hα = kummerRatio hμ β hβ := by
  have hε : (β / α : Ω) ^ n = 1 := by rw [div_pow, ← h, div_self (pow_ne_zero _ α.ne_zero)]
  ext σ
  have hσ := hμ σ (rootsOfUnity.mkOfPowEq _ hε)
  rw [rootsOfUnity.coe_mkOfPowEq, map_div₀] at hσ
  rw [div_eq_div_iff ((map_ne_zero σ).mpr α.ne_zero) α.ne_zero] at hσ
  rw [coe_kummerRatio_apply, coe_kummerRatio_apply, div_eq_div_iff α.ne_zero β.ne_zero]
  linear_combination -hσ

/-- The Kummer ratio is multiplicative in the unit. -/
theorem kummerRatio_mul {α β : Ωˣ} (hα : ∀ σ : Ω ≃ₐ[K] Ω, σ ((α : Ω) ^ n) = (α : Ω) ^ n)
    (hβ : ∀ σ : Ω ≃ₐ[K] Ω, σ ((β : Ω) ^ n) = (β : Ω) ^ n) :
    kummerRatio hμ (α * β) (fun σ ↦ by rw [Units.val_mul, mul_pow, map_mul, hα, hβ]) =
      kummerRatio hμ α hα * kummerRatio hμ β hβ := by
  ext σ
  simp only [coe_kummerRatio_apply, MonoidHom.mul_apply, Subgroup.coe_mul, Units.val_mul, map_mul]
  exact mul_div_mul_comm _ _ _ _

variable [IsAlgClosed Ω] {ζ : Ωˣ} (hζ : IsPrimitiveRoot ζ n) (hμ)

/-- An `n`-th root of a unit of the algebraically closed field `Ω`, as a unit. -/
noncomputable def kummerRoot (x : Ωˣ) : Ωˣ :=
  Units.mk0 (IsAlgClosed.exists_pow_nat_eq (x : Ω) (NeZero.pos n)).choose fun h ↦ x.ne_zero <| by
    rw [← (IsAlgClosed.exists_pow_nat_eq (x : Ω) (NeZero.pos n)).choose_spec, h,
      zero_pow (NeZero.ne n)]

theorem kummerRoot_pow (x : Ωˣ) : ((kummerRoot (n := n) x : Ωˣ) : Ω) ^ n = x :=
  (IsAlgClosed.exists_pow_nat_eq (x : Ω) (NeZero.pos n)).choose_spec

theorem kummerRoot_pow_fixed (x : FixedPoints.subgroup (Ω ≃ₐ[K] Ω) Ωˣ) (σ : Ω ≃ₐ[K] Ω) :
    σ (((kummerRoot (n := n) (x : Ωˣ) : Ωˣ) : Ω) ^ n) =
      ((kummerRoot (n := n) (x : Ωˣ) : Ωˣ) : Ω) ^ n := by
  rw [kummerRoot_pow, apply_coe_fixedPoints x σ]

-- The exponent of an `n`-th root of unity in powers of `ζ`, as a homomorphism.
private noncomputable def toZMod : rootsOfUnity n Ω →* Multiplicative (ZMod n) where
  toFun r := Multiplicative.ofAdd (hζ.zmodEquivRootsOfUnity.symm (Additive.ofMul r))
  map_one' := by rw [ofMul_one, map_zero, ofAdd_zero]
  map_mul' a b := by rw [ofMul_mul, map_add, ofAdd_add]

/-- **The Kummer character** `κ` with values in `ℤ/n`: for a unit `x` fixed by every
`K`-automorphism, `κ(x)(σ)` is the exponent of `σ a / a` in powers of the primitive root `ζ`, for an
`n`-th root `a` of `x`. It is a homomorphism in `x` and in `σ`. -/
noncomputable def kummerChar :
    FixedPoints.subgroup (Ω ≃ₐ[K] Ω) Ωˣ →* ((Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod n)) where
  toFun x := (toZMod hζ).comp (kummerRatio hμ _ (kummerRoot_pow_fixed x))
  map_one' := by
    have h1 := kummerRatio_eq_of_pow_eq (hμ := hμ)
      (kummerRoot_pow_fixed (1 : FixedPoints.subgroup (Ω ≃ₐ[K] Ω) Ωˣ))
      (β := 1) (fun σ ↦ by simp) (by rw [kummerRoot_pow]; simp)
    have h2 : kummerRatio hμ (1 : Ωˣ) (fun σ ↦ by simp) = 1 := by
      ext σ
      simp
    rw [h1, h2, MonoidHom.comp_one]
  map_mul' x y := by
    have h := kummerRatio_eq_of_pow_eq (hμ := hμ) (kummerRoot_pow_fixed (x * y))
      (β := kummerRoot (x : Ωˣ) * kummerRoot (y : Ωˣ))
      (fun τ ↦ by rw [Units.val_mul, mul_pow, map_mul, kummerRoot_pow_fixed, kummerRoot_pow_fixed])
      (by simp only [Units.val_mul, mul_pow, kummerRoot_pow, Subgroup.coe_mul])
    refine MonoidHom.ext fun σ ↦ ?_
    rw [MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, h,
      kummerRatio_mul (kummerRoot_pow_fixed x) (kummerRoot_pow_fixed y), MonoidHom.mul_apply,
      map_mul]

theorem kummerChar_apply (x : FixedPoints.subgroup (Ω ≃ₐ[K] Ω) Ωˣ) (σ : Ω ≃ₐ[K] Ω) :
    kummerChar hμ hζ x σ = Multiplicative.ofAdd (hζ.zmodEquivRootsOfUnity.symm
      (Additive.ofMul (kummerRatio hμ _ (kummerRoot_pow_fixed x) σ))) :=
  (rfl)

/-- **The defining property of the Kummer character**: `ζ ^ κ(x)(σ) = σ a / a` for every `n`-th
root `a` of `x`. -/
theorem pow_val_kummerChar (x : FixedPoints.subgroup (Ω ≃ₐ[K] Ω) Ωˣ) {a : Ω}
    (ha : a ^ n = ((x : Ωˣ) : Ω))
    (σ : Ω ≃ₐ[K] Ω) :
    (ζ : Ω) ^ (Multiplicative.toAdd (kummerChar hμ hζ x σ)).val = σ a / a := by
  have ha0 : a ≠ 0 := fun h ↦ (x : Ωˣ).ne_zero (by rw [← ha, h, zero_pow (NeZero.ne n)])
  have hfix : ∀ τ : Ω ≃ₐ[K] Ω, τ (((Units.mk0 a ha0 : Ωˣ) : Ω) ^ n) =
      ((Units.mk0 a ha0 : Ωˣ) : Ω) ^ n := fun τ ↦ by
    rw [Units.val_mk0, ha, apply_coe_fixedPoints x τ]
  rw [kummerChar_apply, toAdd_ofAdd]
  have h := hζ.coe_zmodEquivRootsOfUnity_apply_natCast (hζ.zmodEquivRootsOfUnity.symm
    (Additive.ofMul (kummerRatio hμ _ (kummerRoot_pow_fixed x) σ))).val
  rw [ZMod.natCast_zmod_val, AddEquiv.apply_symm_apply, toMul_ofMul] at h
  rw [← Units.val_pow_eq_pow_val, ← h, kummerRatio_eq_of_pow_eq (kummerRoot_pow_fixed x) hfix
    (by rw [kummerRoot_pow, Units.val_mk0, ha]), coe_kummerRatio_apply, Units.val_mk0]

end TauCeti
