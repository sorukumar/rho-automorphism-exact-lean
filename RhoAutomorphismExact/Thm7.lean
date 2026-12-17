/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import RhoAutomorphismExact.Defs

/-!
# Theorem 7: Exponential Survival Obstruction for Naive k-Adding Walks

Proves `(1 - 1 / (mk))^L ≤ exp(-L / (mk))` and the forced step-table lower bound
`k ≥ L / (m log(1 / ε))` required to achieve survival probability `≥ ε ∈ (0, 1)`.
-/

public section

namespace RhoAutomorphismExact

theorem naive_walk_survival_obstruction_proof
    {m k L : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    0 ≤ 1 - 1 / ((m : ℝ) * (k : ℝ)) ∧
    (1 - 1 / ((m : ℝ) * (k : ℝ))) ^ L ≤ Real.exp (-((L : ℝ) / ((m : ℝ) * (k : ℝ)))) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ε ≤ (1 - 1 / ((m : ℝ) * (k : ℝ))) ^ L →
      (L : ℝ) / ((m : ℝ) * Real.log (1 / ε)) ≤ (k : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hmk_ge1 : (1 : ℝ) ≤ (m : ℝ) * (k : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hmk_pos : (0 : ℝ) < (m : ℝ) * (k : ℝ) := by positivity
  have hbase_nonneg : 0 ≤ 1 - 1 / ((m : ℝ) * (k : ℝ)) := by
    have hdiv : 1 / ((m : ℝ) * (k : ℝ)) ≤ 1 := (div_le_one hmk_pos).mpr hmk_ge1
    linarith
  have hexp_bound : (1 - 1 / ((m : ℝ) * (k : ℝ))) ^ L ≤ Real.exp (-((L : ℝ) / ((m : ℝ) * (k : ℝ)))) := by
    have h1 : 1 - 1 / ((m : ℝ) * (k : ℝ)) ≤ Real.exp (-(1 / ((m : ℝ) * (k : ℝ)))) := by
      have := Real.add_one_le_exp (-(1 / ((m : ℝ) * (k : ℝ))))
      linarith
    have hpow := pow_le_pow_left₀ hbase_nonneg h1 L
    rw [← Real.exp_nat_mul] at hpow
    convert hpow using 2
    ring
  refine ⟨hbase_nonneg, hexp_bound, ?_⟩
  intro ε hε0 hε1 hsurv
  have hε_le : ε ≤ Real.exp (-((L : ℝ) / ((m : ℝ) * (k : ℝ)))) := le_trans hsurv hexp_bound
  have hlog : Real.log ε ≤ -((L : ℝ) / ((m : ℝ) * (k : ℝ))) := by
    have h := Real.log_le_log hε0 hε_le
    rwa [Real.log_exp] at h
  have hlog_inv : Real.log (1 / ε) = -Real.log ε := by
    rw [one_div, Real.log_inv]
  have hlog_pos : 0 < Real.log (1 / ε) := by
    rw [hlog_inv]
    have : Real.log ε < 0 := Real.log_neg hε0 hε1
    linarith
  have hratio : (L : ℝ) / ((m : ℝ) * (k : ℝ)) ≤ Real.log (1 / ε) := by linarith
  have hmul : (L : ℝ) ≤ Real.log (1 / ε) * ((m : ℝ) * (k : ℝ)) := (div_le_iff₀ hmk_pos).mp hratio
  have hden_pos : 0 < (m : ℝ) * Real.log (1 / ε) := mul_pos hm_pos hlog_pos
  rw [div_le_iff₀ hden_pos]
  linarith

end RhoAutomorphismExact
