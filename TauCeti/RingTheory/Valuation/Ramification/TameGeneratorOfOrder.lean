/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic

/-!
# Tame generators of a given order with a fixed root of unity

Let `R` be a Dedekind domain with fraction field `K`, `K ⊆ Ω` a field extension, `v` a height-one
prime of `R`, `A` a valuation subring of `Ω` (a place of `Ω`) and `G` a group acting on `Ω` by
ring automorphisms, for instance `Gal(Ω/K)` or the absolute Galois group of a number field acting
on a fixed algebraic closure. Fix `m : ℕ` and `ζ ∈ Ω`, in practice a primitive `m`-th root of
unity chosen once for all places.

An element `γ ∈ G` is a *tame generator of order `m`* at `A` above `v` for `ζ`
(`ValuationSubring.IsTameGeneratorOfOrder A K v m ζ γ`) if it lies in the inertia group of `A` and
there are a uniformiser `π ∈ K` at `v` and `y ∈ Ω` with `y ^ m = π` and `γ • y = ζ * y`.
Unlike `ValuationSubring.IsTameGeneratorAt`, which asks for every order prime to `v` and lets the
primitive root depend on the order, the order and the root of unity are prescribed here, so that
tame generators at different places are normalised by the same `ζ`.

## Main definitions

* `ValuationSubring.IsTameGeneratorOfOrder A K v m ζ γ`: `γ` is a tame generator of order `m` at
  `A` above `v` for `ζ`.

## Main results

* `ValuationSubring.IsTameGeneratorOfOrder.ne_zero`: the order is not `0`.
* `ValuationSubring.IsTameGeneratorOfOrder.pow_eq_one`: if `G` acts `K`-linearly, `ζ` is an `m`-th
  root of unity.
* `ValuationSubring.IsTameGeneratorOfOrder.ne_one`: for `ζ ≠ 1`, a tame generator is not the
  identity.
* `ValuationSubring.IsTameGeneratorOfOrder.of_mul`: a tame generator of order `m * k` for `ζ` is
  one of order `m` for `ζ ^ k`.
* `ValuationSubring.IsTameGeneratorOfOrder.inv`: if `γ` fixes `ζ`, then `γ⁻¹` is a tame
  generator for `ζ⁻¹`; `ValuationSubring.IsTameGeneratorOfOrder.smul_eq` shows that it does when
  `m` is a unit at `A` and `ζ ^ m = 1`.
* `ValuationSubring.IsTameGeneratorOfOrder.conj`: translating the place by `g` conjugates tame
  generators, with `ζ` replaced by `g • ζ`.

## Provenance

The predicate follows `New.IsTameGeneratorFor` in
`src/Lib/ClassField/GreenbergWiles/SelmerLevels.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC). There the root of unity is the fixed `New.rootPowHom Ω m 1` and units of `Ω` are
written additively; here `ζ` is a parameter, the uniformiser is read through the `v`-adic
valuation of `K`, as in `ValuationSubring.IsTameGeneratorAt`, and the inertia group is
`ValuationSubring.inertiaGroup` for an arbitrary group acting on `Ω`.
-/

public section

open IsDedekindDomain
open scoped Pointwise

namespace ValuationSubring

variable {R K Ω : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Field Ω] [Algebra K Ω] {G : Type*} [Group G] [MulSemiringAction G Ω]
  (A : ValuationSubring Ω) (v : HeightOneSpectrum R)

variable (K)

/-- **A tame generator of order `m` for `ζ`.** The element `γ` of `G` lies in the inertia group
of `A`, and there are a uniformiser `π ∈ K` at `v` and an `m`-th root `y ∈ Ω` of `π` with
`γ • y = ζ * y`. It is meant for `A` lying over `v` and `ζ` a primitive `m`-th root of unity. -/
@[mk_iff]
structure IsTameGeneratorOfOrder (m : ℕ) (ζ : Ω) (γ : G) : Prop where
  /-- `γ` lies in the inertia group of `A`. -/
  mem_inertiaGroup : γ ∈ A.inertiaGroup G
  /-- `γ` multiplies an `m`-th root of a uniformiser at `v` by `ζ`. -/
  exists_root : ∃ π : K, v.valuation K π = WithZero.exp (-1) ∧
    ∃ y : Ω, y ^ m = algebraMap K Ω π ∧ γ • y = ζ * y

namespace IsTameGeneratorOfOrder

variable {A K v} {m : ℕ} {ζ : Ω} {γ : G}

/-- A uniformiser is not `1`. -/
private theorem uniformiser_ne_one {π : K} (hπ : v.valuation K π = WithZero.exp (-1)) : π ≠ 1 := by
  rintro rfl
  rw [map_one, ← WithZero.exp_zero, WithZero.exp_inj] at hπ
  norm_num at hπ

/-- An `m`-th root of a uniformiser, for `m ≠ 0`, is not `0`. -/
private theorem root_ne_zero (hm : m ≠ 0) {π : K} (hπ : v.valuation K π = WithZero.exp (-1))
    {y : Ω} (hy : y ^ m = algebraMap K Ω π) : y ≠ 0 := by
  rintro rfl
  rw [zero_pow hm, eq_comm, map_eq_zero] at hy
  rw [hy, map_zero] at hπ
  exact WithZero.exp_ne_zero hπ.symm

/-- **The order is not `0`.** No uniformiser is a `0`-th power. -/
theorem ne_zero (h : A.IsTameGeneratorOfOrder K v m ζ γ) : m ≠ 0 := by
  rintro rfl
  obtain ⟨π, hπ, y, hy, -⟩ := h.exists_root
  rw [pow_zero, eq_comm, map_eq_one_iff _ (algebraMap K Ω).injective] at hy
  exact uniformiser_ne_one hπ hy

/-- **The root of unity has order dividing `m`.** If `G` acts `K`-linearly, then `ζ ^ m = 1`. -/
theorem pow_eq_one [SMulCommClass G K Ω] (h : A.IsTameGeneratorOfOrder K v m ζ γ) : ζ ^ m = 1 := by
  obtain ⟨π, hπ, y, hy, hγ⟩ := h.exists_root
  have hy0 := root_ne_zero h.ne_zero hπ hy
  have h_pow : γ • y ^ m = ζ ^ m * y ^ m := by rw [smul_pow', hγ, mul_pow]
  rw [hy, smul_algebraMap, ← hy] at h_pow
  exact (mul_eq_right₀ (pow_ne_zero m hy0)).1 h_pow.symm

/-- **A tame generator for `ζ ≠ 1` is not the identity.** -/
theorem ne_one (h : A.IsTameGeneratorOfOrder K v m ζ γ) (hζ : ζ ≠ 1) : γ ≠ 1 := by
  rintro rfl
  obtain ⟨π, hπ, y, hy, hγ⟩ := h.exists_root
  rw [one_smul] at hγ
  exact hζ ((mul_eq_right₀ (root_ne_zero h.ne_zero hπ hy)).1 hγ.symm)

/-- **Lowering the order.** A tame generator of order `m * k` for `ζ` is a tame generator of order
`m` for `ζ ^ k`: replace the root `y` of the uniformiser by `y ^ k`. -/
theorem of_mul {k : ℕ} (h : A.IsTameGeneratorOfOrder K v (m * k) ζ γ) :
    A.IsTameGeneratorOfOrder K v m (ζ ^ k) γ := by
  obtain ⟨π, hπ, y, hy, hγ⟩ := h.exists_root
  refine ⟨h.mem_inertiaGroup, π, hπ, y ^ k, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, hy]
  · rw [smul_pow', hγ, mul_pow]

/-- **The inverse of a tame generator.** If `γ` fixes `ζ`, then `γ⁻¹` is a tame generator for
`ζ⁻¹`, with the same uniformiser and root. -/
theorem inv (h : A.IsTameGeneratorOfOrder K v m ζ γ) (hζ : γ • ζ = ζ) :
    A.IsTameGeneratorOfOrder K v m ζ⁻¹ γ⁻¹ := by
  obtain ⟨π, hπ, y, hy, hγ⟩ := h.exists_root
  have hy0 := root_ne_zero h.ne_zero hπ hy
  have hζ' : γ⁻¹ • ζ = ζ := by rw [inv_smul_eq_iff, hζ]
  -- apply `γ⁻¹` to `γ • y = ζ * y`
  have h_back : y = ζ * γ⁻¹ • y := by rw [← hζ', ← smul_mul', ← hγ, inv_smul_smul]
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    exact hy0 (by rw [h_back, zero_mul])
  refine ⟨inv_mem h.mem_inertiaGroup, π, hπ, y, hy, ?_⟩
  rw [eq_inv_mul_iff_mul_eq₀ hζ0, ← h_back]

/-- **Inertia fixes the root of unity.** If `m` is a unit at `A` and `ζ ^ m = 1`, then a tame
generator fixes `ζ`. -/
theorem smul_eq (h : A.IsTameGeneratorOfOrder K v m ζ γ) (hm : A.valuation (m : Ω) = 1)
    (hζ : ζ ^ m = 1) : γ • ζ = ζ :=
  smul_eq_of_mem_inertiaGroup_of_pow_eq_one G A h.mem_inertiaGroup hm hζ

/-- **Conjugate tame generators.** If `G` acts `K`-linearly and `γ` is a tame generator at `A`
for `ζ`, then `g * γ * g⁻¹` is a tame generator at `g • A` for `g • ζ`, with the root `g • y`. -/
theorem conj [SMulCommClass G K Ω] (h : A.IsTameGeneratorOfOrder K v m ζ γ) (g : G) :
    (g • A).IsTameGeneratorOfOrder K v m (g • ζ) (g * γ * g⁻¹) := by
  obtain ⟨π, hπ, y, hy, hγ⟩ := h.exists_root
  refine ⟨?_, π, hπ, g • y, ?_, ?_⟩
  · rw [inertiaGroup_smul]
    exact ⟨γ, h.mem_inertiaGroup, rfl⟩
  · rw [← smul_pow', hy, smul_algebraMap]
  · rw [mul_smul, mul_smul, inv_smul_smul, hγ, smul_mul']

end IsTameGeneratorOfOrder

end ValuationSubring
