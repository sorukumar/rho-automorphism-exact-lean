/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import RhoAutomorphismExact.Defs
import RhoAutomorphismExact.Thm2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Theorem 3: Unconditional Finite-N Ramanujan Q(N) Gaussian Sandwich

Proves `√(π N / 2) - 1 ≤ Q(N) ≤ √(π N / 2) + 1` for every `N ≥ 1`, using the exact Ramanujan–Gamma
representation `1 + Q(N) = ∫_{0}^{∞} e^{-x} (1 + x / N)^N dx ≥ ∫_{0}^{∞} e^{-x^2 / (2N)} dx` for the
lower bound and monotone Gaussian Riemann-sum domination for the upper bound.
-/

public section

namespace RhoAutomorphismExact

open scoped BigOperators
open Finset MeasureTheory Set

private lemma exp_sub_half_sq_le_one_add {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (u - u ^ 2 / 2) ≤ 1 + u := by
  let g : ℝ → ℝ := fun y => (1 + y) * Real.exp (y ^ 2 / 2 - y)
  have hderiv : ∀ y : ℝ, HasDerivAt g (y ^ 2 * Real.exp (y ^ 2 / 2 - y)) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ => 1 + z) 1 y := (hasDerivAt_id' y).const_add 1
    have h2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2 - z) (y - 1) y := by
      have hsq : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y := by
        have hsq0 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
          simpa using (hasDerivAt_pow 2 y)
        simpa [mul_div_cancel_left₀] using hsq0.div_const (2 : ℝ)
      exact hsq.fun_sub (hasDerivAt_id' y)
    have h3 : HasDerivAt (fun z : ℝ => Real.exp (z ^ 2 / 2 - z))
        (Real.exp (y ^ 2 / 2 - y) * (y - 1)) y := h2.exp
    convert h1.fun_mul h3 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hderiv y).continuousAt.continuousWithinAt
    · exact fun y _ => (hderiv y).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(hderiv y).deriv]
      exact mul_nonneg (sq_nonneg y) (le_of_lt (Real.exp_pos _))
  have hge : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hge
  have hexp_pos : 0 < Real.exp (u - u ^ 2 / 2) := Real.exp_pos _
  have hprod := mul_le_mul_of_nonneg_right hge (le_of_lt hexp_pos)
  have hcancel : g u * Real.exp (u - u ^ 2 / 2) = 1 + u := by
    dsimp only [g]
    rw [mul_assoc, ← Real.exp_add]
    have hzero : u ^ 2 / 2 - u + (u - u ^ 2 / 2) = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one]
  linarith

private lemma integral_exp_neg_mul_pow_eq_factorial (t : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ t = (t.factorial : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hgam := Real.Gamma_eq_integral ht_pos
  rw [Real.Gamma_nat_eq_factorial t] at hgam
  rw [hgam]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  have hsub : (t : ℝ) + 1 - 1 = (t : ℝ) := by ring
  rw [hsub, Real.rpow_natCast]

private lemma integrableOn_exp_neg_mul_pow (t : ℕ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ t) (Set.Ioi (0 : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hconv := Real.GammaIntegral_convergent ht_pos
  refine hconv.congr_fun (fun x _ => ?_) measurableSet_Ioi
  dsimp only
  have hsub : (t : ℝ) + 1 - 1 = (t : ℝ) := by ring
  rw [hsub, Real.rpow_natCast]

private lemma integral_gaussian_half_N {N : ℕ} (hN : 1 ≤ N) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / (2 * (N : ℝ))) * x ^ 2) =
      Real.sqrt (Real.pi * (N : ℝ) / 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  rw [integral_gaussian_Ioi (1 / (2 * (N : ℝ)))]
  have hdiv : Real.pi / (1 / (2 * (N : ℝ))) = 4 * (Real.pi * (N : ℝ) / 2) := by field_simp; ring
  rw [hdiv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h4]
  ring

private lemma ramanujanQ_sandwich_core {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (Real.pi * (N : ℝ) / 2) - 1 ≤ ramanujanQ N ∧
    ramanujanQ N ≤ Real.sqrt (Real.pi * (N : ℝ) / 2) + 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hQ_lb : Real.sqrt (Real.pi * (N : ℝ) / 2) - 1 ≤ ramanujanQ N := by
    have hsum_eq : 1 + ramanujanQ N = ∑ t ∈ Finset.range (N + 1), birthdaySurvival N t := by
      rw [Finset.sum_range_succ']
      simp [ramanujanQ, birthdaySurvival, add_comm]
    have hterm_eq : ∀ t ∈ Finset.range (N + 1),
        birthdaySurvival N t =
          ∫ x in Set.Ioi (0 : ℝ), ((N.choose t : ℝ) / (N : ℝ) ^ t) * (Real.exp (-x) * x ^ t) := by
      intro t ht
      have ht_le : t ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hfact := (birthday_survival_exact_and_bounds_proof hN ht_le).2.2.1
      rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_pow_eq_factorial, hfact]
      have hchoose : (N.choose t : ℝ) * (t.factorial : ℝ) * ((N - t).factorial : ℝ) = (N.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial ht_le
      have hfac_ne : ((N - t).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (N - t)
      have hpow_ne : (N : ℝ) ^ t ≠ 0 := pow_ne_zero t hN_ne
      rw [← hchoose]
      field_simp [hfac_ne, hpow_ne]
    have hfun_eq : (fun x : ℝ => Real.exp (-x) * (1 + x / (N : ℝ)) ^ N) =
        (fun x : ℝ => ∑ t ∈ Finset.range (N + 1), ((N.choose t : ℝ) / (N : ℝ) ^ t) * (Real.exp (-x) * x ^ t)) := by
      ext x
      have hbinom : (1 + x / (N : ℝ)) ^ N =
          ∑ t ∈ Finset.range (N + 1), (N.choose t : ℝ) * (x / (N : ℝ)) ^ t := by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        simp [mul_comm]
      rw [hbinom, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [div_pow]
      ring
    have hint_sum : 1 + ramanujanQ N =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * (1 + x / (N : ℝ)) ^ N := by
      rw [hsum_eq, Finset.sum_congr rfl hterm_eq]
      rw [← MeasureTheory.integral_finsetSum]
      · rw [hfun_eq]
      · intro t _
        exact (integrableOn_exp_neg_mul_pow t).const_mul _
    have hint_rhs : IntegrableOn (fun x : ℝ => Real.exp (-x) * (1 + x / (N : ℝ)) ^ N) (Set.Ioi (0 : ℝ)) := by
      rw [hfun_eq]
      exact MeasureTheory.integrable_finsetSum _ (fun t _ => (integrableOn_exp_neg_mul_pow t).const_mul _)
    have hint_lhs : IntegrableOn (fun x : ℝ => Real.exp (-(1 / (2 * (N : ℝ))) * x ^ 2)) (Set.Ioi (0 : ℝ)) := by
      rw [integrableOn_Ioi_exp_neg_mul_sq_iff]
      positivity
    have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
        Real.exp (-(1 / (2 * (N : ℝ))) * x ^ 2) ≤ Real.exp (-x) * (1 + x / (N : ℝ)) ^ N := by
      intro x hx
      have hx_nonneg : 0 ≤ x := le_of_lt hx
      have hu_nonneg : 0 ≤ x / (N : ℝ) := div_nonneg hx_nonneg (le_of_lt hN_pos)
      have hstep := exp_sub_half_sq_le_one_add hu_nonneg
      have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hstep N
      rw [← Real.exp_nat_mul] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow (le_of_lt (Real.exp_pos (-x)))
      rw [← Real.exp_add] at hmul
      convert hmul using 2
      field_simp [hN_ne]
      ring
    have hmono := MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hpt
    rw [integral_gaussian_half_N hN, ← hint_sum] at hmono
    linarith
  have hQ_ub : ramanujanQ N ≤ Real.sqrt (Real.pi * (N : ℝ) / 2) + 1 := by
    have hsplit : ramanujanQ N = 1 + ∑ k ∈ Finset.range (N - 1), birthdaySurvival N (k + 2) := by
      unfold ramanujanQ
      have hN_eq : Finset.range N = Finset.range ((N - 1) + 1) := by congr 1; omega
      rw [hN_eq, Finset.sum_range_succ']
      have h0 : birthdaySurvival N (0 + 1) = 1 := by simp [birthdaySurvival]
      rw [h0, add_comm]
    have hterm_le : ∀ k ∈ Finset.range (N - 1),
        birthdaySurvival N (k + 2) ≤
          ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-(1 / (2 * (N : ℝ))) * x ^ 2) := by
      intro k hk
      have hk_le : k + 2 ≤ N := by
        have := Finset.mem_range.mp hk
        omega
      have hub2 := (birthday_survival_exact_and_bounds_proof hN hk_le).2.2.2.1
      have hexp_le : Real.exp (-(((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / (2 * (N : ℝ)))) ≤
          Real.exp (-(1 / (2 * (N : ℝ))) * ((k + 1 : ℕ) : ℝ) ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hnum : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) := by
          push_cast; nlinarith
        have h2N : (0 : ℝ) < 2 * (N : ℝ) := by positivity
        have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt h2N)
        linarith [show (1 / (2 * (N : ℝ))) * ((k + 1 : ℕ) : ℝ) ^ 2 =
            ((k + 1 : ℕ) : ℝ) ^ 2 / (2 * (N : ℝ)) by ring]
      have hconst_le : Real.exp (-(1 / (2 * (N : ℝ))) * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
          ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-(1 / (2 * (N : ℝ))) * x ^ 2) := by
        have hab : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hlen : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
        have hcont : Continuous (fun x : ℝ => Real.exp (-(1 / (2 * (N : ℝ))) * x ^ 2)) := by
          continuity
        have hmono_int := intervalIntegral.integral_mono_on hab
          (intervalIntegrable_const (μ := volume)
            (c := Real.exp (-(1 / (2 * (N : ℝ))) * ((k + 1 : ℕ) : ℝ) ^ 2)))
          (hcont.intervalIntegrable _ _)
          (fun x hx => by
            apply Real.exp_le_exp.mpr
            have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg k) hx.1
            have hxsq : x ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith [hx.2]
            have hcoef : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
            nlinarith)
        simpa [hlen] using hmono_int
      exact le_trans hub2 (le_trans hexp_le hconst_le)
    have hsum_le : ∑ k ∈ Finset.range (N - 1), birthdaySurvival N (k + 2) ≤
        ∫ x in (0 : ℝ)..((N - 1 : ℕ) : ℝ), Real.exp (-(1 / (2 * (N : ℝ))) * x ^ 2) := by
      calc ∑ k ∈ Finset.range (N - 1), birthdaySurvival N (k + 2)
          ≤ ∑ k ∈ Finset.range (N - 1),
              ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-(1 / (2 * (N : ℝ))) * x ^ 2) :=
            Finset.sum_le_sum hterm_le
        _ = ∫ x in ((0 : ℕ) : ℝ)..((N - 1 : ℕ) : ℝ), Real.exp (-(1 / (2 * (N : ℝ))) * x ^ 2) := by
            have hcont : Continuous (fun x : ℝ => Real.exp (-(1 / (2 * (N : ℝ))) * x ^ 2)) := by
              continuity
            exact intervalIntegral.sum_integral_adjacent_intervals
              (fun k _ => hcont.intervalIntegrable _ _)
        _ = ∫ x in (0 : ℝ)..((N - 1 : ℕ) : ℝ), Real.exp (-(1 / (2 * (N : ℝ))) * x ^ 2) := by simp
    have hint_le : ∫ x in (0 : ℝ)..((N - 1 : ℕ) : ℝ), Real.exp (-(1 / (2 * (N : ℝ))) * x ^ 2) ≤
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / (2 * (N : ℝ))) * x ^ 2) := by
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg (N - 1))]
      have hint_Ioi : IntegrableOn (fun x : ℝ => Real.exp (-(1 / (2 * (N : ℝ))) * x ^ 2))
          (Set.Ioi (0 : ℝ)) := by
        rw [integrableOn_Ioi_exp_neg_mul_sq_iff]
        positivity
      exact MeasureTheory.setIntegral_mono_set hint_Ioi
        (Filter.Eventually.of_forall (fun x => le_of_lt (Real.exp_pos _)))
        (Filter.Eventually.of_forall (fun x hx => hx.1))
    rw [integral_gaussian_half_N hN] at hint_le
    linarith
  exact ⟨hQ_lb, hQ_ub⟩

theorem ramanujan_Q_finite_bounds_proof
    {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (Real.pi * (N : ℝ) / 2) - 1 ≤ ramanujanQ N ∧
    ramanujanQ N ≤ Real.sqrt (Real.pi * (N : ℝ) / 2) + 1 ∧
    (∀ (r m : ℕ), 1 ≤ r → 1 ≤ m → m ∣ (r - 1) →
      let Nq := 1 + (r - 1) / m
      Real.sqrt (Real.pi * (r : ℝ) / (2 * (m : ℝ))) ≤ 1 + ramanujanQ Nq ∧
      1 + ramanujanQ Nq ≤ Real.sqrt (Real.pi * (r : ℝ) / (2 * (m : ℝ))) + 2 + Real.sqrt (Real.pi / 2)) := by
  have ⟨hQ_lb, hQ_ub⟩ := ramanujanQ_sandwich_core hN
  refine ⟨hQ_lb, hQ_ub, ?_⟩
  intro r m hr hm hdvd
  let Nq := 1 + (r - 1) / m
  have hNq_ge : 1 ≤ Nq := Nat.le_add_right 1 _
  have ⟨hNq_lb, hNq_ub⟩ := ramanujanQ_sandwich_core hNq_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hmul_Nq : m * Nq = m + (r - 1) := by
    dsimp only [Nq]
    rw [mul_add, mul_one, Nat.mul_div_cancel' hdvd]
  have hge_r : r ≤ m * Nq := by omega
  have hle_rm : m * Nq ≤ r + m := by omega
  have hge_r' : (r : ℝ) / (m : ℝ) ≤ (Nq : ℝ) := by
    rw [div_le_iff₀ hm_pos]
    have : (r : ℝ) ≤ (m : ℝ) * (Nq : ℝ) := by exact_mod_cast hge_r
    linarith
  have hle_rm' : (Nq : ℝ) ≤ (r : ℝ) / (m : ℝ) + 1 := by
    have : (m : ℝ) * (Nq : ℝ) ≤ (r : ℝ) + (m : ℝ) := by exact_mod_cast hle_rm
    have hdiv := div_le_div_of_nonneg_right this (le_of_lt hm_pos)
    have hne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    field_simp [hne] at hdiv ⊢
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · have harg : Real.pi * (r : ℝ) / (2 * (m : ℝ)) ≤ Real.pi * (Nq : ℝ) / 2 := by
      have h1 : Real.pi * ((r : ℝ) / (m : ℝ)) / 2 ≤ Real.pi * (Nq : ℝ) / 2 := by nlinarith
      linarith [show Real.pi * (r : ℝ) / (2 * (m : ℝ)) = Real.pi * ((r : ℝ) / (m : ℝ)) / 2 by ring]
    have hsq := Real.sqrt_le_sqrt harg
    linarith
  · have harg : Real.pi * (Nq : ℝ) / 2 ≤ Real.pi * (r : ℝ) / (2 * (m : ℝ)) + Real.pi / 2 := by
      have h1 : Real.pi * (Nq : ℝ) / 2 ≤ Real.pi * ((r : ℝ) / (m : ℝ) + 1) / 2 := by nlinarith
      linarith [show Real.pi * ((r : ℝ) / (m : ℝ) + 1) / 2 =
          Real.pi * (r : ℝ) / (2 * (m : ℝ)) + Real.pi / 2 by ring]
    have hsq1 := Real.sqrt_le_sqrt harg
    have hsq2 : Real.sqrt (Real.pi * (r : ℝ) / (2 * (m : ℝ)) + Real.pi / 2) ≤
        Real.sqrt (Real.pi * (r : ℝ) / (2 * (m : ℝ))) + Real.sqrt (Real.pi / 2) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have ha : 0 ≤ Real.pi * (r : ℝ) / (2 * (m : ℝ)) := by positivity
      have hb : 0 ≤ Real.pi / 2 := by positivity
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
        Real.sqrt_nonneg (Real.pi * (r : ℝ) / (2 * (m : ℝ))), Real.sqrt_nonneg (Real.pi / 2)]
    linarith

end RhoAutomorphismExact
