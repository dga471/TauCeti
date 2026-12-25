/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.Grid.Parameter.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Interlacing of the two grids at the diagonal node

At the diagonal node `(m, m)` with offset `0`, the doubled parameter of the enlarged grid (where
the space of a node has doubled parameter `-gridParam true`) and that of the ordinary grid
`gridParam false` interlace: for every `x`, the number of entries of `-gridParam true` above `x`,
less the number of entries of `gridParam false` above `x`, is `0` or `1`
(`TauCeti.ThetaLift.gridParam_interlace`). This is the interlacing hypothesis of
the branching pairing between the two Weyl modules at the last node of a theta-lift chain.

Both grids share the same base indices, whose entries are the doubled target parameter shifted by
`e = enlarged.toNat`, together with `m` up blocks centred at the lift weights
`κ_{l+1} = κ + (2 l + 3) g` and `m` down blocks centred at their negatives; the enlarged grid has
one extra base index and block lengths `t + 1`, `t - 1` in place of `t`, `t`. Counting entries above
`x` block by block and comparing the two grids reduces to an induction on `m`: each pair of a lift
weight and its negative contributes a difference in `{0, 1}`, telescoping with the extra base entry.

## Main results

* `TauCeti.ThetaLift.gridParam_interlace`: the interlacing of the two grids at
  the node `(m, m)`.

## Reference

The statement and the counting argument are those of `New.Data.gridParam_interlace` in
`grh/src/New/UpperBound/Objects/Parameters.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`, adapted to the
free-standing `TauCeti.ThetaLift.gridParam` with the lift weight `κ_{l+1}` inlined. It is used by
the branching pairing at the last node, `New.Exchange.exists_isBranchingPairing` in
`src/New/Determinant/AuxiliaryForms/LastPath.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0; descended from lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Finset TauCeti.OneSidedBound

namespace TauCeti.ThetaLift

/-- The number of entries above `x` of the falling block `A, A - 2, …` of length `n`, clamped to
`[0, n]`. -/
private theorem sum_ite_lt_sub_two_mul (x A : ℤ) (n : ℕ) :
    ∑ b : Fin n, (if x < A - 2 * (b : ℤ) then 1 else 0 : ℤ) =
      max 0 (min (n : ℤ) ((A + 1 - x) / 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; omega

/-- The number of entries above `x` of the rising block `A, A + 2, …` of length `n`, clamped to
`[0, n]`. -/
private theorem sum_ite_lt_add_two_mul (x A : ℤ) (n : ℕ) :
    ∑ b : Fin n, (if x < A + 2 * (b : ℤ) then 1 else 0 : ℤ) =
      max 0 (min (n : ℤ) ((A + 2 * n - 1 - x) / 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; omega

/-- Two blocks with step `2` and the same centre `c`, of lengths `n + 1` and `n`, interlace: the
count above `x` of the longer less that of the shorter is `1` below a threshold `low ≤ c - n`, is
`0` above a threshold `high ≥ c + n`, and is always `0` or `1`. -/
private theorem max_min_succ_sub_max_min_mem_Icc (x : ℤ) {n c low high : ℤ} (hn : 0 ≤ n)
    (h_low : low ≤ c - n) (h_high : c + n ≤ high) :
    max 0 (min (n + 1) ((c + n + 1 - x) / 2)) - max 0 (min n ((c + n - x) / 2)) ∈
      Set.Icc (if x < low then 1 else 0 : ℤ) (if x < high then 1 else 0) := by
  rw [Set.mem_Icc]; omega

variable {k κ g t : ℕ}

/-- The induction bounding the difference of the two counts. The base indices stay as sums over
`range`; the block sums are in closed (clamped) form. The bound at the `m`-th step is the indicator
of the next base entry. -/
private theorem interlace_countBound (hk : 0 < k) (hk2 : Even k) (ht : 0 < t)
    (hsize : k + t + 1 ≤ g) (x : ℤ) (M : ℕ) :
    ((∑ n ∈ range (k - 1 + M + 1),
          (if x < -(2 * targetParameter k κ g n) - 1 then 1 else 0 : ℤ))
        + ∑ l ∈ range M,
            max 0 (min ((t : ℤ) + 1)
              ((-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + (t : ℤ) + 1 - x) / 2))
        + ∑ l ∈ range M,
            max 0 (min (((t - 1 : ℕ) : ℤ))
              ((2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + (t : ℤ) - 1 - x) / 2)))
      - ((∑ n ∈ range (k - 1 + M),
            (if x < 2 * targetParameter k κ g n then 1 else 0 : ℤ))
        + ∑ l ∈ range M,
            max 0 (min (t : ℤ) ((2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + (t : ℤ) - x) / 2))
        + ∑ l ∈ range M,
            max 0 (min (t : ℤ) ((-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + (t : ℤ) - x) / 2)))
      ∈ Set.Icc (if x < 2 * targetParameter k κ g (k - 1 + M) then 1 else 0 : ℤ)
          (if x < -(2 * targetParameter k κ g (k - 1 + M)) - 1 then 1 else 0) := by
  have hk2' : k % 2 = 0 := Nat.even_iff.1 hk2
  induction M with
  | zero =>
    simp only [range_zero, sum_empty, add_zero]
    have h_last : targetParameter k κ g (k - 1) = -(κ : ℤ) - 2 * g := by
      have h := targetParameter_sub_one_add hk κ g 0
      simp only [Nat.add_zero] at h
      rw [h]; push_cast; ring
    have hstemA : (∑ n ∈ range (k - 1), if x < 2 * targetParameter k κ g n then (1 : ℤ) else 0) =
        max 0 (min ((k - 1 : ℕ) : ℤ) (((k : ℤ) - 2 + 1 - x) / 2)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans (sum_ite_lt_sub_two_mul x ((k : ℤ) - 2) _)
      have : (2 * targetParameter k κ g (b : ℕ) : ℤ) = (k : ℤ) - 2 - 2 * (b : ℤ) := by
        rw [targetParameter_of_succ_lt _ _ (show (b : ℕ) + 1 < k by omega)]; push_cast; omega
      rw [this]
    have hstemB : (∑ n ∈ range (k - 1),
        if x < -(2 * targetParameter k κ g n) - 1 then (1 : ℤ) else 0) =
          max 0 (min ((k - 1 : ℕ) : ℤ)
            (((1 - (k : ℤ)) + 2 * ((k - 1 : ℕ) : ℤ) - 1 - x) / 2)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans (sum_ite_lt_add_two_mul x (1 - (k : ℤ)) _)
      have : (-(2 * targetParameter k κ g (b : ℕ)) - 1 : ℤ) = (1 - (k : ℤ)) + 2 * (b : ℤ) := by
        rw [targetParameter_of_succ_lt _ _ (show (b : ℕ) + 1 < k by omega)]; push_cast; omega
      rw [this]
    rw [show k - 1 + 1 = (k - 1) + 1 from rfl, Finset.sum_range_succ _ (k - 1),
      hstemA, hstemB, h_last, Set.mem_Icc]
    omega
  | succ m ih =>
    have htp0 : targetParameter k κ g (k - 1 + m) =
        -((κ : ℤ) + (2 * (m : ℤ) + 3) * g) + g := by
      rw [targetParameter_sub_one_add hk κ g m]; ring
    have htp1 : targetParameter k κ g (k - 1 + m + 1) =
        -((κ : ℤ) + (2 * (m : ℤ) + 3) * g) - g := by
      rw [show k - 1 + m + 1 = k - 1 + (m + 1) from rfl, targetParameter_sub_one_add hk κ g (m + 1)]
      push_cast; ring
    -- Peel the new base entries and the new blocks. Peel the ordinary base before the enlarged
    -- base so the two equal-length ranges are not confused.
    rw [show k - 1 + (m + 1) = k - 1 + m + 1 from rfl]
    rw [Finset.sum_range_succ _ (k - 1 + m), Finset.sum_range_succ _ (k - 1 + m + 1),
      Finset.sum_range_succ _ m, Finset.sum_range_succ _ m, Finset.sum_range_succ _ m,
      Finset.sum_range_succ _ m]
    rw [htp0, htp1]
    rw [htp0] at ih
    simp only [Set.mem_Icc] at ih ⊢
    generalize (κ : ℤ) + (2 * (m : ℤ) + 3) * g = C at ih ⊢
    omega

/-- The lowering vanishes at the diagonal node `(m, m)`, where `m + m` is even, so there the
doubled parameter of a node equals its raw entries. -/
private theorem gridParam_diag_eq_gridEntry (e : Bool) (y : GridIndex e (k - 1 + m) t m m) :
    gridParam e k κ g m t 0 m m y = gridEntry e k κ g m t 0 m m y := by
  rw [gridParam_apply]
  have hodd : ¬ Odd (m + m) := by rw [Nat.odd_iff]; omega
  simp [hodd]

/-- At the diagonal node `(m, m)` with offset `0`, the number of entries of the enlarged grid's
doubled parameter `-gridParam true` above `x`, less the number of entries of `gridParam false`
above `x`, lies in `{0, 1}`: the two grids interlace. -/
theorem gridParam_interlace (m : ℕ) (hk : 0 < k) (hk2 : Even k) (ht : 0 < t)
    (hsize : k + t + 1 ≤ g) (x : ℤ) :
    ((#{y : GridIndex true (k - 1 + m) t m m | x < -gridParam true k κ g m t 0 m m y}
      - #{y : GridIndex false (k - 1 + m) t m m | x < gridParam false k κ g m t 0 m m y} : ℤ))
      ∈ Set.Icc 0 1 := by
  have eB : (#{y : GridIndex false (k - 1 + m) t m m | x < gridParam false k κ g m t 0 m m y} : ℤ)
      = (∑ n ∈ range (k - 1 + m), if x < 2 * targetParameter k κ g n then (1 : ℤ) else 0)
        + (∑ l ∈ range m,
            max 0 (min (t : ℤ) ((2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + (t : ℤ) - x) / 2)))
        + (∑ l ∈ range m,
            max 0 (min (t : ℤ) ((-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + (t : ℤ) - x) / 2))) := by
    simp only [gridParam_diag_eq_gridEntry, Finset.card_filter]
    push_cast
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      ← add_assoc]
    simp only [gridEntry_inl, gridEntry_inr_inl, gridEntry_inr_inr]
    simp only [Bool.toNat_false, Nat.add_zero, Nat.sub_zero, Nat.zero_add, Nat.cast_zero, add_zero]
    congr 1
    · congr 1
      · rw [Fin.sum_univ_eq_sum_range
          (fun n ↦ if x < 2 * targetParameter k κ g n then (1 : ℤ) else 0)]
      · rw [Fin.sum_univ_eq_sum_range
          (fun l ↦ ∑ y : Fin t, if x < 2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + (t : ℤ) - 1
            - 2 * (y : ℤ) then (1 : ℤ) else 0)]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [sum_ite_lt_sub_two_mul,
          show (2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + (t : ℤ) - 1 + 1 - x)
            = 2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + (t : ℤ) - x from by ring]
    · rw [Fin.sum_univ_eq_sum_range
        (fun l ↦ ∑ y : Fin t, if x < -2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + (t : ℤ) - 1
          - 2 * (y : ℤ) then (1 : ℤ) else 0)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [sum_ite_lt_sub_two_mul,
        show (-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + (t : ℤ) - 1 + 1 - x)
          = -2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + (t : ℤ) - x from by ring]
  have eA : (#{y : GridIndex true (k - 1 + m) t m m | x < -gridParam true k κ g m t 0 m m y} : ℤ)
      = (∑ n ∈ range (k - 1 + m + 1),
            if x < -(2 * targetParameter k κ g n) - 1 then (1 : ℤ) else 0)
        + (∑ l ∈ range m,
            max 0 (min ((t : ℤ) + 1)
              ((-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + (t : ℤ) + 1 - x) / 2)))
        + (∑ l ∈ range m,
            max 0 (min (((t - 1 : ℕ) : ℤ))
              ((2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + (t : ℤ) - 1 - x) / 2))) := by
    simp only [gridParam_diag_eq_gridEntry, Finset.card_filter]
    push_cast
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      ← add_assoc]
    simp only [gridEntry_inl, gridEntry_inr_inl, gridEntry_inr_inr]
    simp only [Bool.toNat_true, Nat.cast_add, Nat.cast_one, zero_add]
    congr 1
    · congr 1
      · rw [Fin.sum_univ_eq_sum_range
          (fun n ↦ if x < -(2 * targetParameter k κ g n + 1) then (1 : ℤ) else 0)]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [show (-(2 * targetParameter k κ g n + 1) : ℤ) = -(2 * targetParameter k κ g n) - 1
          from by ring]
      · rw [Fin.sum_univ_eq_sum_range
          (fun l ↦ ∑ b : Fin (t + 1), if x < -(2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g)
            + ((t : ℤ) + 1) - 1 - 2 * (b : ℤ)) then (1 : ℤ) else 0)]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [show (∑ b : Fin (t + 1), if x < -(2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g)
              + ((t : ℤ) + 1) - 1 - 2 * (b : ℤ)) then (1 : ℤ) else 0)
            = ∑ b : Fin (t + 1), if x < (-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) - (t : ℤ))
              + 2 * (b : ℤ) then (1 : ℤ) else 0
            from Finset.sum_congr rfl fun b _ ↦ by
              rw [show (-(2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + ((t : ℤ) + 1) - 1
                - 2 * (b : ℤ)) : ℤ)
                = -2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) - (t : ℤ) + 2 * (b : ℤ) from by ring],
          sum_ite_lt_add_two_mul]
        generalize (κ : ℤ) + (2 * (l : ℤ) + 3) * g = C
        push_cast
        omega
    · rw [Fin.sum_univ_eq_sum_range
        (fun l ↦ ∑ b : Fin (t - 1), if x < -(-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g)
          + ((t - 1 : ℕ) : ℤ) - 1 - 2 * (b : ℤ)) then (1 : ℤ) else 0)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show (∑ b : Fin (t - 1), if x < -(-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g)
            + ((t - 1 : ℕ) : ℤ) - 1 - 2 * (b : ℤ)) then (1 : ℤ) else 0)
          = ∑ b : Fin (t - 1), if x < (2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g)
            - ((t - 1 : ℕ) : ℤ) + 1) + 2 * (b : ℤ) then (1 : ℤ) else 0
          from Finset.sum_congr rfl fun b _ ↦ by
            rw [show (-(-2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) + ((t - 1 : ℕ) : ℤ) - 1
              - 2 * (b : ℤ)) : ℤ)
              = 2 * ((κ : ℤ) + (2 * (l : ℤ) + 3) * g) - ((t - 1 : ℕ) : ℤ) + 1 + 2 * (b : ℤ)
              from by ring],
        sum_ite_lt_add_two_mul]
      generalize (κ : ℤ) + (2 * (l : ℤ) + 3) * g = C
      have h1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
      rw [h1]; omega
  rw [eA, eB]
  have key := interlace_countBound (k := k) (κ := κ) (g := g) (t := t) hk hk2 ht hsize x m
  rw [Set.mem_Icc] at key ⊢
  omega

end TauCeti.ThetaLift
