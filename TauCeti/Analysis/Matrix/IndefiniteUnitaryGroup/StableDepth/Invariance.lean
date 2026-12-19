/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.StableDepth
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid.Defs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Invariance, openness, finiteness, and measurability of stable products and depth

This file extends `TauCeti.stableProducts` and `TauCeti.stableDepth` with the structural
properties used when comparing two frames of a hermitian form at one place:

* **Unitriangular left invariance**: `TauCeti.stableProducts_mul_left_of_sub_mem_span` and
  `TauCeti.stableDepth_mul_left_of_sub_mem_span` strengthen `stableProducts_mul_left` and
  `stableDepth_mul_left` from isometries fixing `e₀, …, e_a` pointwise to isometries that are
  unitriangular on the flag `e₀, …, e_a` (`h *ᵥ e b - e b ∈ span {e c | c < b}` for `b ≤ a`).
* **Unipotent right invariance**: `TauCeti.stableProducts_mul_right_of_unipotent` and
  `TauCeti.stableDepth_mul_right_of_unipotent` show that moving the second point `y` alone by a
  transformation `ν` that preserves the isotropic flag modulo `span {e c | c < a}` on vectors
  orthogonal below `a` leaves `𝔡_a(x, x⁻¹ y)` and `stableDepth` unchanged.
* **Openness, measure bounds, and measurability**: when `A` is a topological commutative star ring,
  `C` is open, and `e_a` admits a dual vector `ζ` orthogonal to `e_b` (`b < a`) with
  `⟨e_a, ζ⟩ = 1`, the family `{((x, y), c) | c ∈ 𝔡_a(x, y)}` is open
  (`TauCeti.isOpen_setOf_mem_stableProducts`), each fibre `𝔡_a(x, y)` is open
  (`TauCeti.isOpen_stableProducts`), its measure is nonzero and finite when `(0, 0) ∈ C` and
  `closure C` is compact (`TauCeti.measure_stableProducts_ne_zero`,
  `TauCeti.measure_stableProducts_ne_top`), so the depth is nonzero and finite
  (`TauCeti.stableDepth_ne_zero`, `TauCeti.stableDepth_ne_top`), and `stableDepth` is jointly
  measurable (`TauCeti.measurable_stableDepth`).

## Provenance

Adapted from `New.Floors.PlaceData.isOpen_setOf_mem_stableProducts`, `stableProducts_mul_left`,
`stableProducts_unipotentBelow_mul`, `volume_stableProducts_ne_zero_ne_top`, `depth_ne_zero`,
`depth_ne_top`, `depth_mul_left`, `depth_unipotentBelow_mul`, and `measurable_depth` in
`src/New/Spanning/Frames/Depth.lean` of [grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to arbitrary Gram matrices `J`, vector families `e`, close-pair sets `C`, and
measures `μ`.
-/

public section

open Matrix MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

section Invariance

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [StarRing A]
  {J : Matrix ι ι A} {e : ℕ → ι → A} {C : Set ((ι → A) × (ι → A))}

omit [DecidableEq ι] in
private theorem dotProduct_mulVec_of_mem_span {l : ℕ} {v ω : ι → A}
    (hv : v ∈ Submodule.span A (e '' Set.Iio l))
    (hω : ∀ b < l, star (e b) ⬝ᵥ J *ᵥ ω = 0) :
    star v ⬝ᵥ J *ᵥ ω = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact hω b hb
  | zero => simp
  | add x y _ _ hx hy =>
    simp [star_add, add_dotProduct, hx, hy]
  | smul c x _ hx =>
    simp [star_smul, smul_dotProduct, hx]

omit [DecidableEq ι] [StarRing A] in
private theorem mulVec_mem_span_Iio_of_sub_mem_span {l : ℕ} {h : Matrix ι ι A}
    (h_ut : ∀ b < l, h *ᵥ e b - e b ∈ Submodule.span A (e '' Set.Iio b)) :
    ∀ {v : ι → A}, v ∈ Submodule.span A (e '' Set.Iio l) →
      h *ᵥ v ∈ Submodule.span A (e '' Set.Iio l) := by
  intro v hv
  have hle : Submodule.span A (e '' Set.Iio l) ≤
      (Submodule.span A (e '' Set.Iio l)).comap h.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply]
    have hsub : h *ᵥ e b - e b ∈ Submodule.span A (e '' Set.Iio l) :=
      Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (le_of_lt hb))) (h_ut b hb)
    have heb : e b ∈ Submodule.span A (e '' Set.Iio l) := Submodule.subset_span ⟨b, hb, rfl⟩
    simpa only [sub_add_cancel] using Submodule.add_mem _ hsub heb
  exact hle hv

omit [StarRing A] in
private theorem inv_mulVec_sub_mem_span_of_mulVec_sub_mem_span {a : ℕ} {h : GL ι A}
    (h_ut : ∀ b ≤ a, (h : Matrix ι ι A) *ᵥ e b - e b ∈ Submodule.span A (e '' Set.Iio b)) :
    ∀ b ≤ a, ((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ e b - e b ∈ Submodule.span A (e '' Set.Iio b) := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro hb
    have hinv_span : ∀ {v : ι → A}, v ∈ Submodule.span A (e '' Set.Iio b) →
        ((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ v ∈ Submodule.span A (e '' Set.Iio b) :=
      mulVec_mem_span_Iio_of_sub_mem_span fun c hc ↦ ih c hc (le_trans (le_of_lt hc) hb)
    have h1 : ((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ((h : Matrix ι ι A) *ᵥ e b - e b) ∈
        Submodule.span A (e '' Set.Iio b) := hinv_span (h_ut b hb)
    have h2 : ((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ((h : Matrix ι ι A) *ᵥ e b - e b) =
        -(((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ e b - e b) := by
      rw [mulVec_sub, Matrix.GeneralLinearGroup.inv_mulVec_mulVec, neg_sub]
    rw [h2] at h1
    simpa using Submodule.neg_mem _ h1

private theorem isometry_dotProduct_mulVec_eq {h : GL ι A} (hh : h ∈ unitaryGroupOf J)
    (v ω : ι → A) :
    star v ⬝ᵥ J *ᵥ ((h : Matrix ι ι A) *ᵥ ω) =
      star (((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ v) ⬝ᵥ J *ᵥ ω := by
  have hmem : (h : Matrix ι ι A)ᴴ * J * (h : Matrix ι ι A) = J :=
    (Matrix.mem_unitaryGroupOf_iff.mp hh)
  calc star v ⬝ᵥ J *ᵥ ((h : Matrix ι ι A) *ᵥ ω)
      = star ((h : Matrix ι ι A) *ᵥ (((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ v)) ⬝ᵥ
          J *ᵥ ((h : Matrix ι ι A) *ᵥ ω) := by
        rw [Matrix.GeneralLinearGroup.mulVec_inv_mulVec]
    _ = star (((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ v) ⬝ᵥ
          (((h : Matrix ι ι A)ᴴ * J * (h : Matrix ι ι A)) *ᵥ ω) := by
        simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]
    _ = star (((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ v) ⬝ᵥ J *ᵥ ω := by rw [hmem]

/-- An isometry `h` of the form `J` that is unitriangular on `e₀, …, e_{l-1}` moves the vectors
stable in `Y^(l)` at `g` and `g'` to vectors stable at `h * g` and `h * g'`. -/
theorem IsStableBelow.mulVec_of_sub_mem_span {l : ℕ} {h g g' : GL ι A}
    (hh : h ∈ unitaryGroupOf J)
    (h_ut : ∀ b < l, (h : Matrix ι ι A) *ᵥ e b - e b ∈ Submodule.span A (e '' Set.Iio b))
    {ω : ι → A} (hs : IsStableBelow J e C l g g' ω) :
    IsStableBelow J e C l (h * g) (h * g') ((h : Matrix ι ι A) *ᵥ ω) := by
  have hinv_ut : ∀ b < l,
      ((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ e b - e b ∈ Submodule.span A (e '' Set.Iio b) := by
    cases l with
    | zero => intro b hb; exact (Nat.not_lt_zero b hb).elim
    | succ k =>
      intro b hb
      exact inv_mulVec_sub_mem_span_of_mulVec_sub_mem_span
        (fun c hc ↦ h_ut c (Nat.lt_succ_of_le hc)) b (Nat.lt_succ_iff.mp hb)
  obtain ⟨hort, ω', hω', hC⟩ := isStableBelow_iff.mp hs
  refine isStableBelow_iff.mpr ⟨fun b hb ↦ ?_, (h : Matrix ι ι A) *ᵥ ω', ?_, ?_⟩
  · rw [isometry_dotProduct_mulVec_eq hh]
    have hmem : ((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ e b ∈ Submodule.span A (e '' Set.Iio l) :=
      mulVec_mem_span_Iio_of_sub_mem_span hinv_ut (Submodule.subset_span ⟨b, hb, rfl⟩)
    exact dotProduct_mulVec_of_mem_span hmem hort
  · rw [← mulVec_sub]
    exact mulVec_mem_span_Iio_of_sub_mem_span h_ut hω'
  · simpa only [_root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec,
      Matrix.GeneralLinearGroup.inv_mulVec_mulVec] using hC

/-- An isometry `h` of the form `J` that is unitriangular on `e₀, …, e_a` does not change `𝔡_a`:
`𝔡_a(h * x, y) = 𝔡_a(x, y)`. -/
theorem stableProducts_mul_left_of_sub_mem_span {a : ℕ} {h : GL ι A}
    (hh : h ∈ unitaryGroupOf J)
    (h_ut : ∀ b ≤ a, (h : Matrix ι ι A) *ᵥ e b - e b ∈ Submodule.span A (e '' Set.Iio b))
    (x y : GL ι A) :
    stableProducts J e C a (h * x) y = stableProducts J e C a x y := by
  have hsub {h : GL ι A} (hh : h ∈ unitaryGroupOf J)
      (h_ut : ∀ b ≤ a, (h : Matrix ι ι A) *ᵥ e b - e b ∈ Submodule.span A (e '' Set.Iio b))
      (x : GL ι A) :
      stableProducts J e C a x y ⊆ stableProducts J e C a (h * x) y := by
    intro c hc
    obtain ⟨ω, hs, rfl⟩ := mem_stableProducts_iff.mp hc
    refine mem_stableProducts_iff.mpr ⟨(h : Matrix ι ι A) *ᵥ ω, ?_, ?_⟩
    · rw [mul_assoc]
      exact hs.mulVec_of_sub_mem_span hh fun b hb ↦ h_ut b (le_of_lt hb)
    · rw [isometry_dotProduct_mulVec_eq hh]
      have hinv_a := inv_mulVec_sub_mem_span_of_mulVec_sub_mem_span h_ut a le_rfl
      have hdiff : star (((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ e a - e a) ⬝ᵥ J *ᵥ ω = 0 :=
        dotProduct_mulVec_of_mem_span hinv_a (isStableBelow_iff.mp hs).1
      have hdecomp : ((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ e a =
          (((h⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ e a - e a) + e a := by abel
      rw [hdecomp, star_add, add_dotProduct, hdiff, zero_add]
  refine Subset.antisymm ?_ (hsub hh h_ut x)
  simpa only [inv_mul_cancel_left] using
    hsub (inv_mem hh) (inv_mulVec_sub_mem_span_of_mulVec_sub_mem_span h_ut) (h * x)

/-- An isometry `h` of the form `J` that is unitriangular on `e₀, …, e_a` does not change
`stableDepth`. -/
theorem stableDepth_mul_left_of_sub_mem_span [MeasurableSpace A] {μ : Measure A} {a : ℕ}
    {h : GL ι A} (hh : h ∈ unitaryGroupOf J)
    (h_ut : ∀ b ≤ a, (h : Matrix ι ι A) *ᵥ e b - e b ∈ Submodule.span A (e '' Set.Iio b))
    (x y : GL ι A) :
    stableDepth J e C μ a (h * x) y = stableDepth J e C μ a x y := by
  rw [stableDepth_def, stableDepth_def, stableProducts_mul_left_of_sub_mem_span hh h_ut]

/-- Moving the second point `y` alone by a transformation `ν` that fixes every vector orthogonal
below `a` modulo `span {e b | b < a}` (and similarly for `ν⁻¹`) does not change `𝔡_a(x, x⁻¹ y)`. -/
theorem stableProducts_mul_right_of_unipotent {a : ℕ} {ν : GL ι A}
    (hiso : ∀ b < a, ∀ c < a, star (e b) ⬝ᵥ J *ᵥ e c = 0)
    (hν : ∀ ω, (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ω = 0) →
      (ν : Matrix ι ι A) *ᵥ ω - ω ∈ Submodule.span A (e '' Set.Iio a))
    (hν_inv : ∀ ω, (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ω = 0) →
      ((ν⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ω - ω ∈ Submodule.span A (e '' Set.Iio a))
    (x y : GL ι A) :
    stableProducts J e C a x (x⁻¹ * (ν * y)) = stableProducts J e C a x (x⁻¹ * y) := by
  have hsub {ν : GL ι A}
      (hν : ∀ ω, (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ω = 0) →
        (ν : Matrix ι ι A) *ᵥ ω - ω ∈ Submodule.span A (e '' Set.Iio a))
      (y : GL ι A) :
      stableProducts J e C a x (x⁻¹ * y) ⊆ stableProducts J e C a x (x⁻¹ * (ν * y)) := by
    intro c hc
    obtain ⟨ω, hs, rfl⟩ := mem_stableProducts_iff.mp hc
    obtain ⟨hort, ω', hω', hC⟩ := isStableBelow_iff.mp hs
    have hort' : ∀ b < a, star (e b) ⬝ᵥ J *ᵥ ω' = 0 := by
      intro b hb
      have hdiff : ∀ d ∈ Submodule.span A (e '' Set.Iio a), star (e b) ⬝ᵥ J *ᵥ d = 0 := by
        intro d hd
        induction hd using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨c, hc, rfl⟩ := hz
          exact hiso b hb c hc
        | zero => simp
        | add u v _ _ hu hv => simp [mulVec_add, dotProduct_add, hu, hv]
        | smul r u _ hu => simp [mulVec_smul, dotProduct_smul, hu]
      have h0 := hdiff (ω - ω') hω'
      rw [mulVec_sub, dotProduct_sub, hort b hb, zero_sub, neg_eq_zero] at h0
      exact h0
    have hmem : ω - (ν : Matrix ι ι A) *ᵥ ω' ∈ Submodule.span A (e '' Set.Iio a) := by
      have heq : ω - (ν : Matrix ι ι A) *ᵥ ω' = (ω - ω') - ((ν : Matrix ι ι A) *ᵥ ω' - ω') := by
        abel
      rw [heq]
      exact Submodule.sub_mem _ hω' (hν ω' hort')
    refine mem_stableProducts_iff.mpr ⟨ω, isStableBelow_iff.mpr ⟨hort, (ν : Matrix ι ι A) *ᵥ ω',
      hmem, ?_⟩, rfl⟩
    have hmul : (((x * (x⁻¹ * (ν * y)))⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ
          ((ν : Matrix ι ι A) *ᵥ ω') =
        (((x * (x⁻¹ * y))⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ω' := by
      simp only [mul_inv_cancel_left, _root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec,
        Matrix.GeneralLinearGroup.inv_mulVec_mulVec]
    rwa [hmul]
  refine Subset.antisymm ?_ (hsub hν y)
  simpa only [inv_mul_cancel_left] using hsub hν_inv (ν * y)

/-- Unipotent right invariance for `stableDepth`: moving `y` alone by `ν` leaves
`stableDepth J e C μ a x (x⁻¹ * y)` unchanged. -/
theorem stableDepth_mul_right_of_unipotent [MeasurableSpace A] {μ : Measure A} {a : ℕ}
    {ν : GL ι A} (hiso : ∀ b < a, ∀ c < a, star (e b) ⬝ᵥ J *ᵥ e c = 0)
    (hν : ∀ ω, (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ω = 0) →
      (ν : Matrix ι ι A) *ᵥ ω - ω ∈ Submodule.span A (e '' Set.Iio a))
    (hν_inv : ∀ ω, (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ω = 0) →
      ((ν⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ ω - ω ∈ Submodule.span A (e '' Set.Iio a))
    (x y : GL ι A) :
    stableDepth J e C μ a x (x⁻¹ * (ν * y)) = stableDepth J e C μ a x (x⁻¹ * y) := by
  rw [stableDepth_def, stableDepth_def, stableProducts_mul_right_of_unipotent hiso hν hν_inv]

end Invariance

section TopologyAndMeasure

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [StarRing A]
  [TopologicalSpace A] [IsTopologicalRing A]
  {J : Matrix ι ι A} {e : ℕ → ι → A} {C : Set ((ι → A) × (ι → A))}

/-- When `C` is open and `e_a` admits a dual vector `ζ` orthogonal to `e_b` (`b < a`) with
`⟨e_a, ζ⟩ = 1`, the sets `𝔡_a(x, y)` form an open family in `(x, y)`. -/
theorem isOpen_setOf_mem_stableProducts {a : ℕ} (hC : IsOpen C)
    (hdual : ∃ ζ : ι → A, (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ζ = 0) ∧ star (e a) ⬝ᵥ J *ᵥ ζ = 1) :
    IsOpen {p : (GL ι A × GL ι A) × A | p.2 ∈ stableProducts J e C a p.1.1 p.1.2} := by
  obtain ⟨ζ, hζ_orth, hζ_one⟩ := hdual
  refine isOpen_iff_eventually.mpr ?_
  rintro ⟨⟨x, y⟩, c⟩ hmem_prod
  obtain ⟨ω, hs, hc⟩ := mem_stableProducts_iff.mp hmem_prod
  obtain ⟨hort, ω', hω', hmem⟩ := isStableBelow_iff.mp hs
  let f : (GL ι A × GL ι A) × A → (ι → A) × (ι → A) := fun p ↦
    ((((p.1.1⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ (ω + (p.2 - c) • ζ)),
     ((((p.1.1 * p.1.2)⁻¹ : GL ι A) : Matrix ι ι A) *ᵥ (ω' + (p.2 - c) • ζ)))
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun p : (GL ι A × GL ι A) × A ↦
        ((p.1.1⁻¹ : GL ι A) : Matrix ι ι A)) :=
      Units.continuous_coe_inv.comp (continuous_fst.comp continuous_fst)
    have h2 : Continuous (fun p : (GL ι A × GL ι A) × A ↦
        (((p.1.1 * p.1.2)⁻¹ : GL ι A) : Matrix ι ι A)) :=
      Units.continuous_coe_inv.comp
        ((continuous_fst.comp continuous_fst).mul (continuous_snd.comp continuous_fst))
    have h3 : Continuous (fun p : (GL ι A × GL ι A) × A ↦ ω + (p.2 - c) • ζ) :=
      continuous_const.add ((continuous_snd.sub continuous_const).smul continuous_const)
    have h4 : Continuous (fun p : (GL ι A × GL ι A) × A ↦ ω' + (p.2 - c) • ζ) :=
      continuous_const.add ((continuous_snd.sub continuous_const).smul continuous_const)
    exact (h1.matrix_mulVec h3).prodMk (h2.matrix_mulVec h4)
  have hf_mem : f ((x, y), c) ∈ C := by simpa [f] using hmem
  filter_upwards [(hC.preimage hf_cont).mem_nhds hf_mem] with p hp
  refine mem_stableProducts_iff.mpr
    ⟨ω + (p.2 - c) • ζ, isStableBelow_iff.mpr ⟨fun b hb ↦ ?_, ω' + (p.2 - c) • ζ, ?_, hp⟩, ?_⟩
  · simp [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hort b hb, hζ_orth b hb]
  · simpa [add_sub_add_right_eq_sub] using hω'
  · simp [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hc, hζ_one]

/-- When `C` is open and `e_a` admits a dual vector `ζ` orthogonal to `e_b` (`b < a`), each
fibre `𝔡_a(x, y)` is open. -/
theorem isOpen_stableProducts {a : ℕ} (hC : IsOpen C)
    (hdual : ∃ ζ : ι → A, (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ζ = 0) ∧ star (e a) ⬝ᵥ J *ᵥ ζ = 1)
    (x y : GL ι A) :
    IsOpen (stableProducts J e C a x y) :=
  (isOpen_setOf_mem_stableProducts (J := J) (e := e) hC hdual).preimage
    ((continuous_const (y := (x, y))).prodMk continuous_id)

/-- If `μ` is positive on nonempty open sets, `C` is open containing `(0, 0)`, and `e_a` has a
dual vector orthogonal below `a`, then `μ (𝔡_a(x, y)) ≠ 0`. -/
theorem measure_stableProducts_ne_zero [MeasurableSpace A] (μ : Measure A)
    [μ.IsOpenPosMeasure] {a : ℕ} (hC : IsOpen C) (h0 : ((0 : ι → A), (0 : ι → A)) ∈ C)
    (hdual : ∃ ζ : ι → A, (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ζ = 0) ∧ star (e a) ⬝ᵥ J *ᵥ ζ = 1)
    (x y : GL ι A) :
    μ (stableProducts J e C a x y) ≠ 0 :=
  (isOpen_stableProducts hC hdual x y).measure_ne_zero μ ⟨0, zero_mem_stableProducts h0 a x y⟩

/-- If `μ` is finite on compact sets and `closure C` is compact, then `μ (𝔡_a(x, y)) ≠ ⊤`. -/
theorem measure_stableProducts_ne_top [MeasurableSpace A] (μ : Measure A)
    [IsFiniteMeasureOnCompacts μ] {a : ℕ} (hcomp : IsCompact (closure C)) (x y : GL ι A) :
    μ (stableProducts J e C a x y) ≠ ⊤ := by
  let g : (ι → A) × (ι → A) → A := fun w ↦
    star (e a) ⬝ᵥ J *ᵥ ((x : Matrix ι ι A) *ᵥ w.1)
  have hg_cont : Continuous g := by
    have hmul : Continuous (fun w : (ι → A) × (ι → A) ↦
        J *ᵥ ((x : Matrix ι ι A) *ᵥ w.1)) :=
      continuous_const.matrix_mulVec (continuous_const.matrix_mulVec continuous_fst)
    exact continuous_const.dotProduct hmul
  have hsub : stableProducts J e C a x y ⊆ g '' closure C := by
    intro c hc
    obtain ⟨ω, hs, rfl⟩ := mem_stableProducts_iff.mp hc
    obtain ⟨-, ω', -, hmem⟩ := isStableBelow_iff.mp hs
    refine ⟨_, subset_closure hmem, ?_⟩
    simp [g]
  exact measure_ne_top_of_subset hsub (hcomp.image hg_cont).measure_lt_top.ne

/-- If `μ` is finite on compact sets and `closure C` is compact, then `stableDepth` is nonzero. -/
theorem stableDepth_ne_zero [MeasurableSpace A] (μ : Measure A)
    [IsFiniteMeasureOnCompacts μ] {a : ℕ} (hcomp : IsCompact (closure C)) (x y : GL ι A) :
    stableDepth J e C μ a x y ≠ 0 := by
  rw [stableDepth_def]
  exact ENNReal.inv_ne_zero.mpr (measure_stableProducts_ne_top μ hcomp x y)

/-- If `μ` is positive on nonempty open sets, `C` is open containing `(0, 0)`, and `e_a` has a
dual vector orthogonal below `a`, then `stableDepth` is finite. -/
theorem stableDepth_ne_top [MeasurableSpace A] (μ : Measure A)
    [μ.IsOpenPosMeasure] {a : ℕ} (hC : IsOpen C) (h0 : ((0 : ι → A), (0 : ι → A)) ∈ C)
    (hdual : ∃ ζ : ι → A, (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ζ = 0) ∧ star (e a) ⬝ᵥ J *ᵥ ζ = 1)
    (x y : GL ι A) :
    stableDepth J e C μ a x y ≠ ⊤ := by
  rw [stableDepth_def]
  exact ENNReal.inv_ne_top.mpr (measure_stableProducts_ne_zero μ hC h0 hdual x y)

/-- When `A` is second-countable, `μ` is `s`-finite, `C` is open, and `e_a` has a dual vector
orthogonal below `a`, `stableDepth` is jointly measurable in `(x, y)`. -/
theorem measurable_stableDepth [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [MeasurableSpace (GL ι A)] [BorelSpace (GL ι A)] (μ : Measure A) [SFinite μ] {a : ℕ}
    (hC : IsOpen C)
    (hdual : ∃ ζ : ι → A, (∀ b < a, star (e b) ⬝ᵥ J *ᵥ ζ = 0) ∧ star (e a) ⬝ᵥ J *ᵥ ζ = 1) :
    Measurable (Function.uncurry (stableDepth J e C μ a)) := by
  have : SecondCountableTopology (Matrix ι ι A) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → A))
  have : SecondCountableTopology (Matrix ι ι A)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  have : SecondCountableTopology (GL ι A) :=
    Units.isInducing_embedProduct.secondCountableTopology
  have hopen := isOpen_setOf_mem_stableProducts (J := J) (e := e) hC hdual
  have hmeas : MeasurableSet
      {p : (GL ι A × GL ι A) × A | p.2 ∈ stableProducts J e C a p.1.1 p.1.2} :=
    hopen.measurableSet
  have hfun : Function.uncurry (stableDepth J e C μ a) =
      fun p : GL ι A × GL ι A ↦
        (μ (Prod.mk p ⁻¹'
          {q : (GL ι A × GL ι A) × A | q.2 ∈ stableProducts J e C a q.1.1 q.1.2}))⁻¹ :=
    funext fun ⟨_, _⟩ ↦ stableDepth_def
  rw [hfun]
  exact (_root_.measurable_measure_prodMk_left (ν := μ) hmeas).inv

end TopologyAndMeasure

end TauCeti
