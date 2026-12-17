/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import RhoAutomorphismExact.Defs
import RhoAutomorphismExact.Thm1
import RhoAutomorphismExact.Thm3
import RhoAutomorphismExact.Thm7
import RhoAutomorphismExact.Thm8
import RhoAutomorphismExact.Thm9
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Theorem 10: Concrete Deployed-Curve Tight Security Envelope Synthesis

Synthesizes Theorems 1, 3, 7, 8, and 9 across all nine deployed elliptic curves (`secp256k1`,
`Curve25519`, `NIST P-256`, `NIST P-384`, `NIST P-521`, `BLS12-381`, `BN254`, `Pallas`, and
`Vesta`), certifying exact automorphism divisibility, bit-length envelopes, finite-`N` Ramanujan
collision bounds, naive-walk collapse, universal prime-curve instantiation, tightness ratio
`√(π / 2) ∈ (1.25, 1.26)`, and automorphism bit-gains `1 / 2` (`m = 2`) and `(1.29, 1.30)` (`m = 6`).
-/

public section

namespace RhoAutomorphismExact

open scoped BigOperators
open Finset

private lemma curve_concrete_check {r m bits : ℕ}
    (hm26 : m = 2 ∨ m = 6) (hdvd : m ∣ (r - 1)) (hr13 : 13 < r)
    (hlo : 2 ^ (bits - 1) < r) (hhi : r < 2 ^ bits) :
    let Nq := 1 + (r - 1) / m
    (m = 2 ∨ m = 6) ∧ m ∣ (r - 1) ∧ 13 < r ∧ 2 ^ (bits - 1) < r ∧ r < 2 ^ bits ∧
    Real.sqrt (Real.pi * (r : ℝ) / (2 * (m : ℝ))) ≤ 1 + ramanujanQ Nq ∧
    ramanujanQ Nq ≤ Real.sqrt (Real.pi * (Nq : ℝ) / 2) + 1 ∧
    (1 - 1 / ((m : ℝ) * 32)) ^ (10 * m * 32) ≤ Real.exp (-10) := by
  have hm1 : 1 ≤ m := by omega
  have hr1 : 1 ≤ r := by omega
  have hNq1 : 1 ≤ 1 + (r - 1) / m := Nat.le_add_right 1 _
  have hQ_all := ramanujan_Q_finite_bounds_proof hNq1
  have hQ_quot := hQ_all.2.2 r m hr1 hm1 hdvd
  have hT7 := (naive_walk_survival_obstruction_proof (L := 10 * m * 32) hm1 (by norm_num : 1 ≤ 32)).2.1
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hexp_eq : -(((10 * m * 32 : ℕ) : ℝ) / ((m : ℝ) * (32 : ℕ))) = (-10 : ℝ) := by
    push_cast
    field_simp [hm_ne]
  rw [hexp_eq] at hT7
  refine ⟨hm26, hdvd, hr13, hlo, hhi, hQ_quot.1, hQ_all.2.1, ?_⟩
  simpa using hT7

open Classical in
theorem deployed_curves_tight_security_envelope_proof :
    (∀ c ∈ deployedCurves,
      let r := c.1; let m := c.2.1; let bits := c.2.2; let Nq := 1 + (r - 1) / m
      (m = 2 ∨ m = 6) ∧ m ∣ (r - 1) ∧ 13 < r ∧ 2 ^ (bits - 1) < r ∧ r < 2 ^ bits ∧
      Real.sqrt (Real.pi * (r : ℝ) / (2 * (m : ℝ))) ≤ 1 + ramanujanQ Nq ∧
      ramanujanQ Nq ≤ Real.sqrt (Real.pi * (Nq : ℝ) / 2) + 1 ∧
      (1 - 1 / ((m : ℝ) * 32)) ^ (10 * m * 32) ≤ Real.exp (-10)) ∧
    (∀ (r m : ℕ) [Fact (Nat.Prime r)], (m = 2 ∨ m = 6) → m ∣ (r - 1) → 13 < r →
      ∃ Λ : Subgroup (ZMod r)ˣ, Nat.card Λ = m ∧
        Nat.card (Quotient (MulAction.orbitRel Λ (ZMod r))) = 1 + (r - 1) / m ∧
        (∀ u : Λ, (u.1 : ZMod r) ≠ 2 ∧ (u.1 : ZMod r) ≠ 4) ∧
        (∀ (q : ℕ) (a b : Fin q → ZMod r) (g : ZMod r),
          ((ggmBadSet Λ a b g).card : ℝ) / (r : ℝ) ≤ ((m * q.choose 2 + q + 1 : ℕ) : ℝ) / (r : ℝ)) ∧
        (∀ q : ℕ, (1 / 2 : ℝ) ≤ ((m * q.choose 2 + q + 1 : ℕ) : ℝ) / (r : ℝ) →
          Real.sqrt (((r : ℝ) - 2) / (m : ℝ)) ≤ (q : ℝ))) ∧
    (∀ (r : ℝ) (m : ℕ), 0 < r → 1 ≤ m →
      Real.sqrt (Real.pi * r / (2 * (m : ℝ))) / Real.sqrt (r / (m : ℝ)) = Real.sqrt (Real.pi / 2)) ∧
    ((125 / 100 : ℝ) < Real.sqrt (Real.pi / 2) ∧ Real.sqrt (Real.pi / 2) < (126 / 100 : ℝ)) ∧
    ((1 / 2 : ℝ) * Real.logb 2 2 = 1 / 2) ∧
    ((129 / 100 : ℝ) < (1 / 2 : ℝ) * Real.logb 2 6 ∧ (1 / 2 : ℝ) * Real.logb 2 6 < (130 / 100 : ℝ)) := by
  have hcurves : ∀ c ∈ deployedCurves,
      let r := c.1; let m := c.2.1; let bits := c.2.2; let Nq := 1 + (r - 1) / m
      (m = 2 ∨ m = 6) ∧ m ∣ (r - 1) ∧ 13 < r ∧ 2 ^ (bits - 1) < r ∧ r < 2 ^ bits ∧
      Real.sqrt (Real.pi * (r : ℝ) / (2 * (m : ℝ))) ≤ 1 + ramanujanQ Nq ∧
      ramanujanQ Nq ≤ Real.sqrt (Real.pi * (Nq : ℝ) / 2) + 1 ∧
      (1 - 1 / ((m : ℝ) * 32)) ^ (10 * m * 32) ≤ Real.exp (-10) := by
    intro c hc
    simp only [deployedCurves, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact curve_concrete_check (Or.inr rfl) (by norm_num [secp256k1_r])
        (by norm_num [secp256k1_r]) (by norm_num [secp256k1_r]) (by norm_num [secp256k1_r])
    · exact curve_concrete_check (Or.inl rfl) (by norm_num [curve25519_r])
        (by norm_num [curve25519_r]) (by norm_num [curve25519_r]) (by norm_num [curve25519_r])
    · exact curve_concrete_check (Or.inl rfl) (by norm_num [nistP256_r])
        (by norm_num [nistP256_r]) (by norm_num [nistP256_r]) (by norm_num [nistP256_r])
    · exact curve_concrete_check (Or.inl rfl) (by norm_num [nistP384_r])
        (by norm_num [nistP384_r])
        (by rw [show (384 - 1 : ℕ) = 256 + 127 by norm_num, pow_add]; norm_num [nistP384_r])
        (by rw [show (384 : ℕ) = 256 + 128 by norm_num, pow_add]; norm_num [nistP384_r])
    · exact curve_concrete_check (Or.inl rfl) (by norm_num [nistP521_r])
        (by norm_num [nistP521_r])
        (by rw [show (521 - 1 : ℕ) = 256 + (256 + 8) by norm_num, pow_add, pow_add]; norm_num [nistP521_r])
        (by rw [show (521 : ℕ) = 256 + (256 + 9) by norm_num, pow_add, pow_add]; norm_num [nistP521_r])
    · exact curve_concrete_check (Or.inr rfl) (by norm_num [bls12_381_r])
        (by norm_num [bls12_381_r]) (by norm_num [bls12_381_r]) (by norm_num [bls12_381_r])
    · exact curve_concrete_check (Or.inr rfl) (by norm_num [bn254_r])
        (by norm_num [bn254_r]) (by norm_num [bn254_r]) (by norm_num [bn254_r])
    · exact curve_concrete_check (Or.inr rfl) (by norm_num [pallas_r])
        (by norm_num [pallas_r]) (by norm_num [pallas_r]) (by norm_num [pallas_r])
    · exact curve_concrete_check (Or.inr rfl) (by norm_num [vesta_r])
        (by norm_num [vesta_r]) (by norm_num [vesta_r]) (by norm_num [vesta_r])
  have huniv : ∀ (r m : ℕ) [Fact (Nat.Prime r)], (m = 2 ∨ m = 6) → m ∣ (r - 1) → 13 < r →
      ∃ Λ : Subgroup (ZMod r)ˣ, Nat.card Λ = m ∧
        Nat.card (Quotient (MulAction.orbitRel Λ (ZMod r))) = 1 + (r - 1) / m ∧
        (∀ u : Λ, (u.1 : ZMod r) ≠ 2 ∧ (u.1 : ZMod r) ≠ 4) ∧
        (∀ (q : ℕ) (a b : Fin q → ZMod r) (g : ZMod r),
          ((ggmBadSet Λ a b g).card : ℝ) / (r : ℝ) ≤ ((m * q.choose 2 + q + 1 : ℕ) : ℝ) / (r : ℝ)) ∧
        (∀ q : ℕ, (1 / 2 : ℝ) ≤ ((m * q.choose 2 + q + 1 : ℕ) : ℝ) / (r : ℝ) →
          Real.sqrt (((r : ℝ) - 2) / (m : ℝ)) ≤ (q : ℝ)) := by
    intro r m _ hm26 hdvd hr13
    have hm_pos : 0 < m := by omega
    have hm_ge2 : 2 ≤ m := by omega
    obtain ⟨Λ, hΛ⟩ := (automorphism_quotient_card_proof (⊥ : Subgroup (ZMod r)ˣ)).2.2.2.2.2.2 m hm_pos hdvd
    have hT1 := automorphism_quotient_card_proof Λ
    have hT8 := cycle_escape_and_positive_twist_tradeoff_proof.1 Λ (Or.inl ⟨hΛ.symm ▸ hm26, hr13⟩)
    refine ⟨Λ, hΛ, hΛ ▸ hT1.2.2.2.2.1, hT8.1, ?_, ?_⟩
    · intro q a b g
      have hT9 := automorphism_ggm_shoup_lower_bound_proof Λ a b g
      rw [← hΛ]
      exact hT9.2.1
    · intro q hhalf
      have hT9 := automorphism_ggm_shoup_lower_bound_proof Λ (fun _ : Fin q => 0) (fun _ : Fin q => 0) 0
      rw [← hΛ]
      exact hT9.2.2.2 (hΛ.symm ▸ hm_ge2) (hΛ.symm ▸ hhalf)
  have hratio : ∀ (r : ℝ) (m : ℕ), 0 < r → 1 ≤ m →
      Real.sqrt (Real.pi * r / (2 * (m : ℝ))) / Real.sqrt (r / (m : ℝ)) = Real.sqrt (Real.pi / 2) := by
    intro r m hr hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hrm_pos : 0 < r / (m : ℝ) := div_pos hr hm_pos
    have hsplit : Real.pi * r / (2 * (m : ℝ)) = (Real.pi / 2) * (r / (m : ℝ)) := by ring
    rw [hsplit, Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 2)]
    have hsq_ne : Real.sqrt (r / (m : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hrm_pos)
    exact mul_div_cancel_right₀ _ hsq_ne
  have hpi_bounds : (125 / 100 : ℝ) < Real.sqrt (Real.pi / 2) ∧ Real.sqrt (Real.pi / 2) < (126 / 100 : ℝ) := by
    have hgt := Real.pi_gt_d2
    have hlt := Real.pi_lt_d2
    constructor
    · rw [Real.lt_sqrt (by norm_num)]
      linarith
    · rw [Real.sqrt_lt' (by norm_num)]
      linarith
  have hlog2 : (1 / 2 : ℝ) * Real.logb 2 2 = 1 / 2 := by
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hlog6 : (129 / 100 : ℝ) < (1 / 2 : ℝ) * Real.logb 2 6 ∧ (1 / 2 : ℝ) * Real.logb 2 6 < (130 / 100 : ℝ) := by
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    rw [Real.logb]
    constructor
    · rw [show (1 / 2 : ℝ) * (Real.log 6 / Real.log 2) = Real.log 6 / (2 * Real.log 2) by ring]
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 100) (by positivity)]
      have h1 : (129 : ℝ) * (2 * Real.log 2) = 2 * Real.log ((2 : ℝ) ^ (129 : ℕ)) := by
        rw [Real.log_pow]; ring
      have h2 : Real.log 6 * 100 = 2 * Real.log ((6 : ℝ) ^ (50 : ℕ)) := by
        rw [Real.log_pow]; ring
      rw [h1, h2]
      have hpow : ((2 : ℝ) ^ (129 : ℕ)) < ((6 : ℝ) ^ (50 : ℕ)) := by norm_num
      linarith [Real.log_lt_log (by positivity) hpow]
    · rw [show (1 / 2 : ℝ) * (Real.log 6 / Real.log 2) = Real.log 6 / (2 * Real.log 2) by ring]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 100)]
      have h1 : Real.log 6 * 100 = 2 * Real.log ((6 : ℝ) ^ (50 : ℕ)) := by
        rw [Real.log_pow]; ring
      have h2 : (130 : ℝ) * (2 * Real.log 2) = 2 * Real.log ((2 : ℝ) ^ (130 : ℕ)) := by
        rw [Real.log_pow]; ring
      rw [h1, h2]
      have hpow : ((6 : ℝ) ^ (50 : ℕ)) < ((2 : ℝ) ^ (130 : ℕ)) := by norm_num
      linarith [Real.log_lt_log (by positivity) hpow]
  exact ⟨hcurves, huniv, hratio, hpi_bounds, hlog2, hlog6⟩

end RhoAutomorphismExact
