/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import RhoAutomorphismExact.Defs
import RhoAutomorphismExact.Thm5
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Theorem 8: Sharp Doubling-Escape Threshold and Positive-Twist Cost Tradeoff

Proves:
- Doubling-escape safety (`2 ∉ U` and `4 ∉ U`, hence no nonzero fixed points or 2-cycles under
  `x ↦ [2x]`) for every prime `r > 13` when `|U| ∈ {2, 6}` and every prime `r > 17` when `|U| = 4`.
- Sharpness witness at `r = 17, |U| = 4` (`4 ∈ U`, giving a universal doubling 2-cycle).
- Positive-twist (`λ_t = 1`) all-length immunity in `ℤ` paired with its strict `√m` cost penalty.
-/

public section

namespace RhoAutomorphismExact

open scoped BigOperators
open Finset

private lemma prime_le_of_dvd_4095 {r : ℕ} (hr : Nat.Prime r) (h : r ∣ 4095) : r ≤ 13 := by
  have hfac : 4095 = 3 * (3 * (5 * (7 * 13))) := by norm_num
  rw [hfac] at h
  rcases hr.dvd_mul.mp h with h1 | h2
  · exact le_trans (Nat.le_of_dvd (by norm_num) h1) (by norm_num)
  · rcases hr.dvd_mul.mp h2 with h3 | h4
    · exact le_trans (Nat.le_of_dvd (by norm_num) h3) (by norm_num)
    · rcases hr.dvd_mul.mp h4 with h5 | h6
      · exact le_trans (Nat.le_of_dvd (by norm_num) h5) (by norm_num)
      · rcases hr.dvd_mul.mp h6 with h7 | h8
        · exact le_trans (Nat.le_of_dvd (by norm_num) h7) (by norm_num)
        · exact Nat.le_of_dvd (by norm_num) h8

private lemma prime_le_of_dvd_255 {r : ℕ} (hr : Nat.Prime r) (h : r ∣ 255) : r ≤ 17 := by
  have hfac : 255 = 3 * (5 * 17) := by norm_num
  rw [hfac] at h
  rcases hr.dvd_mul.mp h with h1 | h2
  · exact le_trans (Nat.le_of_dvd (by norm_num) h1) (by norm_num)
  · rcases hr.dvd_mul.mp h2 with h3 | h4
    · exact le_trans (Nat.le_of_dvd (by norm_num) h3) (by norm_num)
    · exact Nat.le_of_dvd (by norm_num) h4

private lemma not_mem_of_pow_dvd {r a m : ℕ} [Fact (Nat.Prime r)] (ha : 1 ≤ a ^ m)
    (hpow : (a : ZMod r) ^ m = 1) : r ∣ (a ^ m - 1) := by
  rw [← ZMod.natCast_eq_zero_iff]
  rw [Nat.cast_sub ha, Nat.cast_pow, Nat.cast_one, hpow, sub_self]

theorem cycle_escape_and_positive_twist_tradeoff_proof :
    (∀ {r : ℕ} [Fact (Nat.Prime r)] (U : Subgroup (ZMod r)ˣ),
      (((Nat.card U = 2 ∨ Nat.card U = 6) ∧ 13 < r) ∨ (Nat.card U = 4 ∧ 17 < r)) →
      (∀ u : U, (u.1 : ZMod r) ≠ 2 ∧ (u.1 : ZMod r) ≠ 4) ∧
      (∀ x : ZMod r, x ≠ 0 →
        (¬∃ u : U, (2 : ZMod r) * x = (u.1 : ZMod r) * x) ∧
        (¬∃ u : U, (2 : ZMod r) * ((2 : ZMod r) * x) = (u.1 : ZMod r) * x))) ∧
    (∃ U : Subgroup (ZMod 17)ˣ, Nat.card U = 4 ∧
      ∃ u : U, (u.1 : ZMod 17) = 4 ∧ ∀ x : ZMod 17, (2 : ZMod 17) * ((2 : ZMod 17) * x) = (u.1 : ZMod 17) * x) ∧
    (∀ {L k : ℕ}, 1 ≤ L → 1 ≤ k → ∀ (idx : Fin L → Fin k),
      let lam : Fin L → ℤ := fun _ => 1
      (∀ j : Fin k, stepWeight lam idx j = ((Finset.univ.filter (fun t : Fin L => idx t = j)).card : ℤ)) ∧
      (∃ j : Fin k, 0 < stepWeight lam idx j) ∧
      ¬(∀ (x₀ : ℤ) (Radd : Fin k → ℤ), walkEval Radd lam idx x₀ = x₀)) ∧
    (∀ (m : ℕ) (r : ℝ), 2 ≤ m → 0 < r →
      (m : ℝ) * Real.sqrt (Real.pi * r / (2 * (m : ℝ))) = Real.sqrt (Real.pi * (m : ℝ) * r / 2) ∧
      Real.sqrt (Real.pi * r / 2) < (m : ℝ) * Real.sqrt (Real.pi * r / (2 * (m : ℝ)))) := by
  have hpart1 : ∀ {r : ℕ} [Fact (Nat.Prime r)] (U : Subgroup (ZMod r)ˣ),
      (((Nat.card U = 2 ∨ Nat.card U = 6) ∧ 13 < r) ∨ (Nat.card U = 4 ∧ 17 < r)) →
      (∀ u : U, (u.1 : ZMod r) ≠ 2 ∧ (u.1 : ZMod r) ≠ 4) ∧
      (∀ x : ZMod r, x ≠ 0 →
        (¬∃ u : U, (2 : ZMod r) * x = (u.1 : ZMod r) * x) ∧
        (¬∃ u : U, (2 : ZMod r) * ((2 : ZMod r) * x) = (u.1 : ZMod r) * x)) := by
    intro r _ U hcond
    have hr : Nat.Prime r := Fact.out
    have hpow_one : ∀ u : U, (u.1 : ZMod r) ^ Nat.card U = 1 := by
      classical
      intro u
      have hu : u ^ Nat.card U = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      have h1 : (u.1 : (ZMod r)ˣ) ^ Nat.card U = 1 := by
        rw [← Subgroup.coe_pow, hu]
        rfl
      rw [← Units.val_pow_eq_pow_val, h1]
      rfl
    have hne : ∀ u : U, (u.1 : ZMod r) ≠ 2 ∧ (u.1 : ZMod r) ≠ 4 := by
      intro u
      have hu := hpow_one u
      rcases hcond with ⟨hm26, hr13⟩ | ⟨hm4, hr17⟩
      · have hpow6 : (u.1 : ZMod r) ^ 6 = 1 := by
          rcases hm26 with h2 | h6
          · rw [h2] at hu
            calc (u.1 : ZMod r) ^ 6 = ((u.1 : ZMod r) ^ 2) ^ 3 := by ring
              _ = 1 ^ 3 := by rw [hu]
              _ = 1 := one_pow 3
          · rwa [h6] at hu
        constructor
        · intro h2
          rw [h2] at hpow6
          have hdvd : r ∣ (2 ^ 6 - 1) := not_mem_of_pow_dvd (by norm_num) (by simpa using hpow6)
          have hdvd' : r ∣ 4095 := dvd_trans hdvd (by norm_num : 63 ∣ 4095)
          have hle := prime_le_of_dvd_4095 hr hdvd'
          omega
        · intro h4
          rw [h4] at hpow6
          have hdvd : r ∣ (4 ^ 6 - 1) := not_mem_of_pow_dvd (by norm_num) (by simpa using hpow6)
          have hle := prime_le_of_dvd_4095 hr (by simpa using hdvd)
          omega
      · rw [hm4] at hu
        constructor
        · intro h2
          rw [h2] at hu
          have hdvd : r ∣ (2 ^ 4 - 1) := not_mem_of_pow_dvd (by norm_num) (by simpa using hu)
          have hdvd' : r ∣ 255 := dvd_trans hdvd (by norm_num : 15 ∣ 255)
          have hle := prime_le_of_dvd_255 hr hdvd'
          omega
        · intro h4
          rw [h4] at hu
          have hdvd : r ∣ (4 ^ 4 - 1) := not_mem_of_pow_dvd (by norm_num) (by simpa using hu)
          have hle := prime_le_of_dvd_255 hr (by simpa using hdvd)
          omega
    refine ⟨hne, fun x hx => ⟨?_, ?_⟩⟩
    · rintro ⟨u, hux⟩
      exact (hne u).1 (mul_right_cancel₀ hx hux.symm)
    · rintro ⟨u, hux⟩
      have h4x : (u.1 : ZMod r) * x = (4 : ZMod r) * x := by
        calc (u.1 : ZMod r) * x = (2 : ZMod r) * ((2 : ZMod r) * x) := hux.symm
          _ = (4 : ZMod r) * x := by ring
      exact (hne u).2 (mul_right_cancel₀ hx h4x)
  have hpart2 : ∃ U : Subgroup (ZMod 17)ˣ, Nat.card U = 4 ∧
      ∃ u : U, (u.1 : ZMod 17) = 4 ∧ ∀ x : ZMod 17, (2 : ZMod 17) * ((2 : ZMod 17) * x) = (u.1 : ZMod 17) * x := by
    let g : (ZMod 17)ˣ := ⟨(4 : ZMod 17), (13 : ZMod 17), by decide, by decide⟩
    refine ⟨Subgroup.zpowers g, ?_, ⟨g, Subgroup.mem_zpowers g⟩, rfl, fun x => ?_⟩
    · rw [Nat.card_zpowers]
      have hg4 : g ^ 4 = 1 := by
        apply Units.ext
        change ((4 : ZMod 17) ^ 4) = 1
        decide
      have hg2 : g ^ 2 ≠ 1 := by
        intro h
        have hv : (4 : ZMod 17) ^ 2 = 1 := by simpa [g] using congrArg Units.val h
        revert hv; decide
      have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one hg4
      have hpos : 0 < orderOf g := orderOf_pos g
      have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
      have hcases : orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 4 := by omega
      rcases hcases with h1 | h2 | h3 | h4
      · exfalso
        have : g ^ 2 = 1 := by
          have h1' : g = 1 := orderOf_eq_one_iff.mp h1
          simp [h1']
        exact hg2 this
      · exfalso
        exact hg2 (h2 ▸ pow_orderOf_eq_one g)
      · exfalso
        rw [h3] at hdvd
        revert hdvd; decide
      · exact h4
    · change (2 : ZMod 17) * ((2 : ZMod 17) * x) = (4 : ZMod 17) * x
      ring
  have hpart3 : ∀ {L k : ℕ}, 1 ≤ L → 1 ≤ k → ∀ (idx : Fin L → Fin k),
      let lam : Fin L → ℤ := fun _ => 1
      (∀ j : Fin k, stepWeight lam idx j = ((Finset.univ.filter (fun t : Fin L => idx t = j)).card : ℤ)) ∧
      (∃ j : Fin k, 0 < stepWeight lam idx j) ∧
      ¬(∀ (x₀ : ℤ) (Radd : Fin k → ℤ), walkEval Radd lam idx x₀ = x₀) := by
    intro L k hL _ idx
    let lam : Fin L → ℤ := fun _ => 1
    have hsw : ∀ j : Fin k, stepWeight lam idx j = ((Finset.univ.filter (fun t : Fin L => idx t = j)).card : ℤ) := by
      intro j
      unfold stepWeight suffixProd
      simp [lam]
    have hpos : ∃ j : Fin k, 0 < stepWeight lam idx j := by
      let t₀ : Fin L := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hL⟩
      refine ⟨idx t₀, ?_⟩
      rw [hsw]
      have hmem : t₀ ∈ Finset.univ.filter (fun t : Fin L => idx t = idx t₀) := by simp
      exact_mod_cast Finset.card_pos.mpr ⟨t₀, hmem⟩
    have hno : ¬(∀ (x₀ : ℤ) (Radd : Fin k → ℤ), walkEval Radd lam idx x₀ = x₀) := by
      intro hall
      have hcrit := (affine_walk_unrolling_and_fruitless_criterion_proof.{0, 0} lam idx).2.1.mp hall
      rcases hpos with ⟨j, hj⟩
      have h0 := hcrit.2 j
      omega
    exact ⟨hsw, hpos, hno⟩
  have hpart4 : ∀ (m : ℕ) (r : ℝ), 2 ≤ m → 0 < r →
      (m : ℝ) * Real.sqrt (Real.pi * r / (2 * (m : ℝ))) = Real.sqrt (Real.pi * (m : ℝ) * r / 2) ∧
      Real.sqrt (Real.pi * r / 2) < (m : ℝ) * Real.sqrt (Real.pi * r / (2 * (m : ℝ))) := by
    intro m r hm hr
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hpi : 0 < Real.pi := Real.pi_pos
    have heq : (m : ℝ) * Real.sqrt (Real.pi * r / (2 * (m : ℝ))) = Real.sqrt (Real.pi * (m : ℝ) * r / 2) := by
      have h1 : (m : ℝ) * Real.sqrt (Real.pi * r / (2 * (m : ℝ))) =
          Real.sqrt ((m : ℝ) ^ 2 * (Real.pi * r / (2 * (m : ℝ)))) := by
        rw [Real.sqrt_mul (sq_nonneg (m : ℝ)), Real.sqrt_sq (le_of_lt hm_pos)]
      rw [h1]
      congr 1
      field_simp [hm_ne]
    refine ⟨heq, ?_⟩
    rw [heq]
    apply Real.sqrt_lt_sqrt (by positivity)
    have hpr : 0 < Real.pi * r / 2 := by positivity
    have : Real.pi * (m : ℝ) * r / 2 = (m : ℝ) * (Real.pi * r / 2) := by ring
    rw [this]
    nlinarith
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end RhoAutomorphismExact
