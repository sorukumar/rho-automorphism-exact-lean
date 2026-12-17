/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import RhoAutomorphismExact.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Theorem 2: Exact Finite-N Birthday Survival Identity and Two-Sided Exponential Bounds

Proves exact factorial expression `S(N, t) = N! / ((N - t)! N^t)`, unconditional upper bound
`exp(-t(t - 1) / (2N))` for all `t ≤ N`, and unconditional lower bound
`exp(-t(t - 1) / (2N) - t(t - 1)(2t - 1) / (6N^2))` for all `t ≤ N / 2`.
-/

public section

namespace RhoAutomorphismExact

open scoped BigOperators
open Finset

private lemma sum_range_cast (t : ℕ) :
    ∑ i ∈ Finset.range t, (i : ℝ) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
  induction t with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private lemma sum_range_sq_cast (t : ℕ) :
    ∑ i ∈ Finset.range t, (i : ℝ) ^ 2 = (t : ℝ) * ((t : ℝ) - 1) * (2 * (t : ℝ) - 1) / 6 := by
  induction t with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private lemma prod_range_le_prod {f g : ℕ → ℝ} :
    ∀ t : ℕ, (∀ i < t, 0 ≤ f i) → (∀ i < t, f i ≤ g i) →
      ∏ i ∈ Finset.range t, f i ≤ ∏ i ∈ Finset.range t, g i := by
  intro t
  induction t with
  | zero => intro _ _; simp
  | succ n ih =>
      intro hf hfg
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have h1 : 0 ≤ ∏ i ∈ Finset.range n, f i :=
        Finset.prod_nonneg (fun i hi => hf i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
      have h2 : 0 ≤ g n := le_trans (hf n (Nat.lt_succ_self n)) (hfg n (Nat.lt_succ_self n))
      exact mul_le_mul (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
        (fun i hi => hfg i (Nat.lt_succ_of_lt hi))) (hfg n (Nat.lt_succ_self n)) (hf n (Nat.lt_succ_self n))
        (le_trans h1 (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)) (fun i hi => hfg i (Nat.lt_succ_of_lt hi))))

private lemma exp_neg_sub_sq_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - x ^ 2) ≤ 1 - x := by
  let g : ℝ → ℝ := fun u => (1 - u) * Real.exp (u + u ^ 2)
  have hderiv : ∀ u : ℝ, HasDerivAt g (u * (1 - 2 * u) * Real.exp (u + u ^ 2)) u := by
    intro u
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) u := (hasDerivAt_id' u).const_sub 1
    have h2 : HasDerivAt (fun y : ℝ => y + y ^ 2) (1 + 2 * u) u := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u)
      exact (hasDerivAt_id' u).fun_add hsq
    have h3 : HasDerivAt (fun y : ℝ => Real.exp (y + y ^ 2)) (Real.exp (u + u ^ 2) * (1 + 2 * u)) u :=
      h2.exp
    convert h1.fun_mul h3 using 1
    ring
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact fun u _ => (hderiv u).continuousAt.continuousWithinAt
    · exact fun u _ => (hderiv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hderiv u).deriv]
      have hpos : 0 < Real.exp (u + u ^ 2) := Real.exp_pos _
      have hu0 : 0 ≤ u := le_of_lt hu.1
      have hu1 : 0 ≤ 1 - 2 * u := by linarith [hu.2]
      exact mul_nonneg (mul_nonneg hu0 hu1) (le_of_lt hpos)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hx_mem : x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hx0, hx1⟩
  have hge : g 0 ≤ g x := hmono h0_mem hx_mem hx0
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hge
  have hexp_pos : 0 < Real.exp (-x - x ^ 2) := Real.exp_pos _
  have hprod := mul_le_mul_of_nonneg_right hge (le_of_lt hexp_pos)
  have hcancel : g x * Real.exp (-x - x ^ 2) = 1 - x := by
    dsimp only [g]
    rw [mul_assoc, ← Real.exp_add]
    have hzero : x + x ^ 2 + (-x - x ^ 2) = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one]
  linarith

private lemma birthdaySurvival_eq_factorial {N : ℕ} (hN : 1 ≤ N) :
    ∀ t ≤ N, birthdaySurvival N t = (N.factorial : ℝ) / (((N - t).factorial : ℝ) * (N : ℝ) ^ t) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  intro t
  induction t with
  | zero =>
      intro _
      simp [birthdaySurvival, Nat.factorial_ne_zero]
  | succ k ih =>
      intro ht
      have hk_le : k ≤ N := Nat.le_of_succ_le ht
      have hk_lt : k < N := Nat.lt_of_succ_le ht
      rw [birthdaySurvival, Finset.prod_range_succ]
      change birthdaySurvival N k * (1 - (k : ℝ) / (N : ℝ)) = _
      rw [ih hk_le]
      have hsub : N - k = (N - (k + 1)) + 1 := by omega
      have hfac_step : ((N - k).factorial : ℝ) = ((N - k : ℕ) : ℝ) * ((N - (k + 1)).factorial : ℝ) := by
        conv_lhs => rw [hsub, Nat.factorial_succ]
        push_cast [hsub]
        ring
      have hsub_cast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
      have hsub_ne : ((N - k : ℕ) : ℝ) ≠ 0 := by
        have hpos_sub : 0 < N - k := Nat.sub_pos_of_lt hk_lt
        exact_mod_cast ne_of_gt hpos_sub
      have hfac_ne : ((N - (k + 1)).factorial : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (N - (k + 1))
      have hterm : 1 - (k : ℝ) / (N : ℝ) = ((N - k : ℕ) : ℝ) / (N : ℝ) := by
        rw [hsub_cast]
        field_simp
      rw [hfac_step, hterm]
      field_simp [hN_ne, hsub_ne, hfac_ne]
      ring

theorem birthday_survival_exact_and_bounds_proof
    {N t : ℕ} (hN : 1 ≤ N) (ht : t ≤ N) :
    0 < birthdaySurvival N t ∧ birthdaySurvival N t ≤ 1 ∧
    birthdaySurvival N t = (N.factorial : ℝ) / (((N - t).factorial : ℝ) * (N : ℝ) ^ t) ∧
    birthdaySurvival N t ≤ Real.exp (-((t : ℝ) * ((t : ℝ) - 1) / (2 * (N : ℝ)))) ∧
    (t ≤ N / 2 →
      Real.exp (-((t : ℝ) * ((t : ℝ) - 1) / (2 * (N : ℝ))) -
        (t : ℝ) * ((t : ℝ) - 1) * (2 * (t : ℝ) - 1) / (6 * (N : ℝ) ^ 2)) ≤ birthdaySurvival N t) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hpos : 0 < birthdaySurvival N t := by
    unfold birthdaySurvival
    apply Finset.prod_pos
    intro i hi
    have hi_lt : i < N := lt_of_lt_of_le (Finset.mem_range.mp hi) ht
    have hi_lt' : (i : ℝ) < (N : ℝ) := by exact_mod_cast hi_lt
    have hdiv : (i : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr hi_lt'
    linarith
  have hle1 : birthdaySurvival N t ≤ 1 := by
    unfold birthdaySurvival
    have h1 : ∏ _i ∈ Finset.range t, (1 : ℝ) = 1 := by simp
    rw [← h1]
    apply prod_range_le_prod t
    · intro i hi
      have hi_le' : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt (lt_of_lt_of_le hi ht)
      have hdiv : (i : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hi_le'
      linarith
    · intro i _
      have hdiv : 0 ≤ (i : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg i) (le_of_lt hN_pos)
      linarith
  have hfact := birthdaySurvival_eq_factorial hN t ht
  have hub : birthdaySurvival N t ≤ Real.exp (-((t : ℝ) * ((t : ℝ) - 1) / (2 * (N : ℝ)))) := by
    have hprod_le : birthdaySurvival N t ≤ ∏ i ∈ Finset.range t, Real.exp (-((i : ℝ) / (N : ℝ))) := by
      unfold birthdaySurvival
      apply prod_range_le_prod t
      · intro i hi
        have hi_le' : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt (lt_of_lt_of_le hi ht)
        have hdiv : (i : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hi_le'
        linarith
      · intro i _
        have := Real.add_one_le_exp (-((i : ℝ) / (N : ℝ)))
        linarith
    calc birthdaySurvival N t
        ≤ ∏ i ∈ Finset.range t, Real.exp (-((i : ℝ) / (N : ℝ))) := hprod_le
      _ = Real.exp (∑ i ∈ Finset.range t, -((i : ℝ) / (N : ℝ))) := (Real.exp_sum _ _).symm
      _ = Real.exp (-((t : ℝ) * ((t : ℝ) - 1) / (2 * (N : ℝ)))) := by
            congr 1
            rw [Finset.sum_neg_distrib, ← Finset.sum_div, sum_range_cast]
            ring
  have hlb : t ≤ N / 2 →
      Real.exp (-((t : ℝ) * ((t : ℝ) - 1) / (2 * (N : ℝ))) -
        (t : ℝ) * ((t : ℝ) - 1) * (2 * (t : ℝ) - 1) / (6 * (N : ℝ) ^ 2)) ≤ birthdaySurvival N t := by
    intro hhalf
    have hprod_ge : ∏ i ∈ Finset.range t, Real.exp (-((i : ℝ) / (N : ℝ)) - ((i : ℝ) / (N : ℝ)) ^ 2) ≤
        birthdaySurvival N t := by
      unfold birthdaySurvival
      apply prod_range_le_prod t
      · intro i _
        exact le_of_lt (Real.exp_pos _)
      · intro i hi
        have h2i : 2 * i ≤ N := by omega
        have h2i' : 2 * (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2i
        have hx0 : 0 ≤ (i : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg i) (le_of_lt hN_pos)
        have hx1 : (i : ℝ) / (N : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        exact exp_neg_sub_sq_le_one_sub hx0 hx1
    calc Real.exp (-((t : ℝ) * ((t : ℝ) - 1) / (2 * (N : ℝ))) -
            (t : ℝ) * ((t : ℝ) - 1) * (2 * (t : ℝ) - 1) / (6 * (N : ℝ) ^ 2))
        = Real.exp (∑ i ∈ Finset.range t, (-((i : ℝ) / (N : ℝ)) - ((i : ℝ) / (N : ℝ)) ^ 2)) := by
            congr 1
            rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, sum_range_cast]
            have hsq_sum : ∑ i ∈ Finset.range t, ((i : ℝ) / (N : ℝ)) ^ 2 =
                (∑ i ∈ Finset.range t, (i : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
              simp_rw [div_pow, ← Finset.sum_div]
            rw [hsq_sum, sum_range_sq_cast]
            ring
      _ = ∏ i ∈ Finset.range t, Real.exp (-((i : ℝ) / (N : ℝ)) - ((i : ℝ) / (N : ℝ)) ^ 2) :=
            Real.exp_sum _ _
      _ ≤ birthdaySurvival N t := hprod_ge
  exact ⟨hpos, hle1, hfact, hub, hlb⟩

end RhoAutomorphismExact
