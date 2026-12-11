/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.BesselSystem
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr

/-!
# Filling data

Fix a CM field `E` with `f` infinite places and a shape: `ϱ` hyperbolic planes and a finite set
`κ` of `k` indices. Let `G₁` be the unitary group of the split form of `diag(1_κ, -1)` with `ϱ`
hyperbolic planes, with a Haar measure `μ` and the quotient measure `μq` of `𝖴 \ G₁`.

**Filling data** (`TauCeti.SecondMoment.Filling`) consist of a prime `N ≥ 5` and a finite idele
`π` with `π conj(π) = N`; primes `p₀, p₁ ≠ N` and sets of `f` chosen places above them; a
generator `ϖ` of the different with `conj ϖ = -ϖ`; a real `b`; an open free subgroup `K_X` of the
stabiliser of the standard lattice in `U(X₀)(𝔸_f)`, `X₀ = 𝒪_E^κ`; and a Bessel system with
parameters `(b, f)` at each infinite place.

Only the independent conditions of the source are fields: of the sizes, `(200 f k rd_E)¹⁰⁰⁰ ≤ b`,
`2^{-ϱ} ≤ b⁻⁶`, `1000 (2ϱ + 2)⁹ ≤ k` and `k ≤ f`. The integrality of `π` and the other sizes are
theorems.

## Main definitions

* `TauCeti.SecondMoment.Filling E ϱ κ μ μq`: filling data.
* `TauCeti.SecondMoment.Filling.M`: the level `M = p₀ p₁`.
* `TauCeti.SecondMoment.Filling.kappa`: the real numbers `κ_v = M v(ϖ)/(2πi)`.
* `TauCeti.SecondMoment.Filling.besselDegree`: the product `deg = ∏_v deg_v` of the degrees.

## Main results

* `TauCeti.SecondMoment.Filling.π_mem`: `π` is integral; `coe_kappa`: `κ_v` is real.
* `TauCeti.SecondMoment.Filling.le_b`, `M_mem_Icc`, `ten_pow_five_le`, `mul_finrank_le`,
  `pow_chain`: the other size conditions.

## Implementation notes

Freeness reads `Γ ⊓ g K_X g⁻¹ = ⊥` for the rational points `Γ` and all `g`
(`TauCeti.mackeySubgroup`), and `t` vanishes modulo `w` when `|t_w| < 1`.

## References

* Adapted from `New.Filling` in `grh-lean` (revision `72fead1`,
  `grh/src/New/Spanning/Unfolding/Setup.lean`, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField Matrix MeasureTheory
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.SecondMoment

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] (ϱ : ℕ)
  (κ : Type*) [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  (μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))))

/-- **Filling data** over the CM field `E`, for `ϱ` hyperbolic planes and the index set `κ` of
`X₀`, with `k = #κ` and `f` the number of infinite places of `E`. -/
structure Filling where
  /-- The prime `N`. -/
  N : ℕ
  /-- `N` is prime. -/
  prime_N : N.Prime
  /-- `5 ≤ N`. -/
  five_le_N : 5 ≤ N
  /-- The finite idele `π`. -/
  π : 𝔸ᶠ[E]ˣ
  /-- `π conj(π) = N`. -/
  π_mul_star : (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]) = N
  /-- At each finite place `w`, `π_w` is a unit, or `w` has norm `N` and `π_{conj w}` is a unit. -/
  π_unit_or (w : HeightOneSpectrum (𝓞 E)) : Valued.v ((π : 𝔸ᶠ[E]) w) = 1 ∨
    Ideal.absNorm w.asIdeal = N ∧ Valued.v ((π : 𝔸ᶠ[E]) w.conjPlace) = 1
  /-- The primes `p₀, p₁`. -/
  p : Fin 2 → ℕ
  /-- `p_i` is prime. -/
  prime_p (i : Fin 2) : (p i).Prime
  /-- `p_i ≠ N`. -/
  p_ne_N (i : Fin 2) : p i ≠ N
  /-- The parameter `b`. -/
  b : ℝ
  /-- `b¹⁰ ≤ p_i`. -/
  pow_ten_le_p (i : Fin 2) : b ^ 10 ≤ p i
  /-- `p_i ≤ b¹¹`. -/
  p_le_pow_eleven (i : Fin 2) : (p i : ℝ) ≤ b ^ 11
  /-- The places chosen for `p_i`. -/
  chosen : Fin 2 → Finset (HeightOneSpectrum (𝓞 E))
  /-- `f` places are chosen for each `p_i`. -/
  card_chosen (i : Fin 2) : (chosen i).card = Fintype.card (InfinitePlace E)
  /-- The places chosen for `p_i` have norm `p_i`. -/
  absNorm_of_mem_chosen {i : Fin 2} {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ chosen i → Ideal.absNorm w.asIdeal = p i
  /-- No place is chosen twice. -/
  disjoint_chosen : Disjoint (chosen 0) (chosen 1)
  /-- No conjugate of a chosen place is chosen. -/
  conjPlace_notMem_chosen {i j : Fin 2} {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ chosen i → w.conjPlace ∉ chosen j
  /-- `M = p₀ p₁` divides an integral adele `t` exactly when `t` and `conj t` vanish modulo every
  chosen place. -/
  dvd_iff (t : FiniteAdeleRing.integralAdeles (𝓞 E) E) :
    ((p 0 * p 1 : ℕ) : FiniteAdeleRing.integralAdeles (𝓞 E) E) ∣ t ↔
      ∀ i, ∀ w ∈ chosen i, Valued.v ((t : 𝔸ᶠ[E]) w) < 1 ∧ Valued.v (star (t : 𝔸ᶠ[E]) w) < 1
  /-- The generator `ϖ` of the different. -/
  ϖ : 𝓞 E
  /-- `conj ϖ = -ϖ`. -/
  conj_ϖ : ringOfIntegersComplexConj E ϖ = -ϖ
  /-- `ϖ` generates the different of `E`. -/
  differentIdeal_eq : differentIdeal ℤ (𝓞 E) = Ideal.span {ϖ}
  /-- `(200 f k rd_E)¹⁰⁰⁰ ≤ b`. -/
  pow_le_b : (200 * Fintype.card (InfinitePlace E) * Fintype.card κ * rootDiscr E) ^ 1000 ≤ b
  /-- `2^{-ϱ} ≤ b⁻⁶`. -/
  inv_two_pow_le : 2⁻¹ ^ ϱ ≤ b⁻¹ ^ 6
  /-- `1000 (2ϱ + 2)⁹ ≤ k`. -/
  pow_le_card : 1000 * (2 * ϱ + 2) ^ 9 ≤ Fintype.card κ
  /-- `k ≤ f`. -/
  card_le : Fintype.card κ ≤ Fintype.card (InfinitePlace E)
  /-- The level `K_X`. -/
  level : Subgroup (finiteAdelicUnitaryGroup E κ)
  /-- `K_X` is an open subgroup of the stabiliser of the standard lattice. -/
  isUnitaryLevel : IsUnitaryLevel level
  /-- `K_X` is free. -/
  free (g : finiteAdelicUnitaryGroup E κ) :
    mackeySubgroup g level (FramedHermitianSpace.standard E κ).finiteRationalPoints = ⊥
  /-- A Bessel system with parameters `(b, f)` at each infinite place. -/
  besselSystem : InfinitePlace E → BesselSystem ϱ 1 μ μq b (Fintype.card (InfinitePlace E))

namespace Filling

variable {E ϱ κ μ μq} (S : Filling E ϱ κ μ μq)

/-- The level `M = p₀ p₁`. -/
abbrev M : ℕ := S.p 0 * S.p 1

/-- The real number `κ_v = M v(ϖ)/(2πi)`, where `v(ϖ) = Φ.embedding v ϖ` for a CM type `Φ`,
taken as the real part (`TauCeti.SecondMoment.Filling.coe_kappa`). -/
noncomputable def kappa (Φ : CMType E) (v : InfinitePlace E) : ℝ :=
  (S.M * Φ.embedding v S.ϖ / (2 * Real.pi * Complex.I)).re

/-- The product `deg = ∏_v deg_v` of the degrees of the Bessel systems. -/
noncomputable def besselDegree : ℝ := ∏ v, (S.besselSystem v).deg

/-- The product of the degrees is positive. -/
theorem besselDegree_pos : 0 < S.besselDegree :=
  Finset.prod_pos fun v _ ↦ (S.besselSystem v).deg_pos

/-- `κ_v` is real: it equals `M v(ϖ)/(2πi)`. -/
theorem coe_kappa (Φ : CMType E) (v : InfinitePlace E) :
    (S.kappa Φ v : ℂ) = S.M * Φ.embedding v S.ϖ / (2 * Real.pi * Complex.I) := by
  have h : conj (Φ.embedding v (S.ϖ : E)) = -Φ.embedding v (S.ϖ : E) := by
    rw [← complexEmbedding_complexConj, ← coe_ringOfIntegersComplexConj, S.conj_ϖ]
    simp
  rw [kappa, ← Complex.conj_eq_iff_re]
  simp [h, map_ofNat]

/-- `π` is integral: `π_w` is a unit, or `|π_w| = |N|_w` since `π_{conj w}` is a unit. -/
theorem π_mem : (S.π : 𝔸ᶠ[E]) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  refine FiniteAdeleRing.mem_integralAdeles.mpr fun w ↦ ?_
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  obtain h | ⟨-, h⟩ := S.π_unit_or w
  · exact h.le
  have hN := congrArg (fun a : 𝔸ᶠ[E] ↦ Valued.v (a w)) S.π_mul_star
  simp only [FiniteAdeleRing.mul_apply, map_mul, FiniteAdeleRing.valued_star_apply, h,
    mul_one] at hN
  rw [hN, ← HeightOneSpectrum.mem_adicCompletionIntegers]
  exact FiniteAdeleRing.mem_integralAdeles.mp
    ((FiniteAdeleRing.integralAdeles _ E).natCast_mem _) w

include S in
/-- The factors of `200 f k rd_E`: `1 ≤ f`, `1000 ≤ k` and `1 ≤ rd_E`. -/
private theorem factors : (1 : ℝ) ≤ Fintype.card (InfinitePlace E) ∧
    (1000 : ℝ) ≤ Fintype.card κ ∧ 1 ≤ rootDiscr E :=
  ⟨by exact_mod_cast Fintype.card_pos, by exact_mod_cast
    (Nat.le_mul_of_pos_right _ (by positivity)).trans S.pow_le_card,
    TauCeti.NumberField.one_le_rootDiscr E⟩

/-- The bounds by `b`: `1000 ≤ b`, `f ≤ b/1000`, `k ≤ b`, `rd_E ≤ b` and `ϱ + 1 ≤ b`. -/
theorem le_b : 1000 ≤ S.b ∧ (Fintype.card (InfinitePlace E) : ℝ) ≤ S.b / 1000 ∧
    (Fintype.card κ : ℝ) ≤ S.b ∧ rootDiscr E ≤ S.b ∧ (ϱ + 1 : ℝ) ≤ S.b := by
  obtain ⟨hf, hk, hrd⟩ := S.factors
  have := mul_le_mul hf hk (by norm_num) (by positivity)
  have := mul_le_mul hf hrd zero_le_one (by positivity)
  have := mul_le_mul hk hrd (by norm_num) (by positivity)
  have hb := (le_self_pow₀ (by nlinarith) (by norm_num)).trans S.pow_le_b
  have := S.pow_le_card
  have hϱ : (ϱ + 1 : ℝ) ≤ Fintype.card κ := by
    exact_mod_cast (by nlinarith [Nat.le_self_pow (show 9 ≠ 0 by norm_num) (2 * ϱ + 2)] :
      ϱ + 1 ≤ Fintype.card κ)
  rw [le_div_iff₀ (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- `b¹⁹ ≤ M ≤ b²³`. -/
theorem M_mem_Icc : (S.M : ℝ) ∈ Set.Icc (S.b ^ 19) (S.b ^ 23) := by
  have hb : 1 ≤ S.b := by linarith [S.le_b.1]
  have := pow_le_pow_right₀ hb (show 19 ≤ 20 by norm_num)
  have := pow_le_pow_right₀ hb (show 22 ≤ 23 by norm_num)
  have := S.pow_ten_le_p 0
  have := S.p_le_pow_eleven 1
  push_cast [M]
  constructor <;> nlinarith [S.pow_ten_le_p 1, S.p_le_pow_eleven 0, (S.p 0).cast_nonneg (α := ℝ),
    pow_pos (by linarith : (0 : ℝ) < S.b) 10]

/-- `b⁶ ≤ 2^ϱ`, a restatement of `2^{-ϱ} ≤ b⁻⁶`. -/
theorem pow_six_le_two_pow : S.b ^ 6 ≤ 2 ^ ϱ := by
  have h := S.inv_two_pow_le
  rw [inv_pow, inv_pow] at h
  exact (inv_le_inv₀ (by positivity) (pow_pos (by linarith [S.le_b.1]) 6)).mp h

include S in
/-- `10⁵ ≤ ϱ`: `2¹⁰²⁰⁰⁰ ≤ (200 f k rd_E)⁶⁰⁰⁰ ≤ b⁶ ≤ 2^ϱ`. -/
theorem ten_pow_five_le : 10 ^ 5 ≤ ϱ := by
  obtain ⟨hf, hk, hrd⟩ := S.factors
  have h1 : (2 : ℝ) ^ 17 ≤
      200 * Fintype.card (InfinitePlace E) * Fintype.card κ * rootDiscr E := by
    nlinarith [mul_le_mul hf hk (by norm_num) (by positivity)]
  have h2 : (2 : ℝ) ^ (17 * 1000 * 6) ≤ 2 ^ ϱ := by
    rw [pow_mul, pow_mul]
    exact (pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ (by positivity) h1 _).trans S.pow_le_b) 6).trans S.pow_six_le_two_pow
  have := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2
  omega

include S in
/-- `(ϱ + 1)[E : ℚ] ≤ 2^{2ϱ}`. -/
theorem mul_finrank_le : (ϱ + 1) * Module.finrank ℚ E ≤ 2 ^ (2 * ϱ) := by
  have hf : Module.finrank ℚ E = 2 * Fintype.card (InfinitePlace E) := by
    rw [IsTotallyComplex.finrank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      nrRealPlaces_eq_zero_iff.mpr inferInstance, zero_add]
  have hb : 1 ≤ S.b := by linarith [S.le_b.1]
  have h2f : (2 * Fintype.card (InfinitePlace E) : ℝ) ≤ 2 ^ ϱ := by
    have := S.le_b.2.1
    have := S.pow_six_le_two_pow
    nlinarith [le_self_pow₀ hb (by norm_num : (6 : ℕ) ≠ 0)]
  have hϱ : (ϱ + 1 : ℝ) ≤ 2 ^ ϱ := by exact_mod_cast Nat.lt_two_pow_self
  rw [hf, pow_mul', sq]
  exact_mod_cast mul_le_mul hϱ h2f (by positivity) (by positivity)

include S in
/-- With `n = ϱ + 1`: `10¹⁰ n⁴ ≤ n⁶`, `3 n⁶ + 12 ≤ n⁷` and `n⁷ ≤ k`. -/
theorem pow_chain : 10 ^ 10 * (ϱ + 1) ^ 4 ≤ (ϱ + 1) ^ 6 ∧
    3 * (ϱ + 1) ^ 6 + 12 ≤ (ϱ + 1) ^ 7 ∧ (ϱ + 1) ^ 7 ≤ Fintype.card κ := by
  have hϱ := S.ten_pow_five_le
  have h2 : 10 ^ 10 ≤ (ϱ + 1) ^ 2 := by nlinarith
  have h6 := Nat.one_le_pow 6 (ϱ + 1) (by omega)
  refine ⟨by nlinarith [Nat.zero_le ((ϱ + 1) ^ 4)], by rw [pow_succ]; nlinarith,
    le_trans ?_ S.pow_le_card⟩
  exact (Nat.pow_le_pow_right (by omega) (by norm_num : 7 ≤ 9)).trans
    ((Nat.pow_le_pow_left (by omega) 9).trans (Nat.le_mul_of_pos_left _ (by norm_num)))

end Filling

end TauCeti.SecondMoment
