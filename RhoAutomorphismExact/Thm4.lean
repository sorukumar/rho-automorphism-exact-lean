/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import RhoAutomorphismExact.Defs
import Mathlib.FieldTheory.Finite.Basic

/-!
# Theorem 4: Exact Useful-vs-Degenerate Quotient Collision Counting

Proves via explicit bijections over `(ZMod r)^4` that among `m r^2 (r - 1)` nonzero quotient
collisions, exactly `m r (r - 1)^2` are useful (`b₁ ≠ λ b₂`, uniquely recovering `d`), yielding
exact probability `(r - 1) / r = 1 - 1 / r`.
-/

public section

namespace RhoAutomorphismExact

open scoped BigOperators
open Finset

open Classical in
theorem useful_quotient_collision_exact_prob_proof
    {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ) (d : ZMod r) :
    let m := Nat.card Λ
    let total := Finset.univ.filter (fun q : ZMod r × ZMod r × ZMod r × ZMod r =>
      ∃ u : Λ, q.1 + d * q.2.1 = (u.1 : ZMod r) * (q.2.2.1 + d * q.2.2.2) ∧ q.2.2.1 + d * q.2.2.2 ≠ 0)
    let useful := Finset.univ.filter (fun q : ZMod r × ZMod r × ZMod r × ZMod r =>
      ∃ u : Λ, q.1 + d * q.2.1 = (u.1 : ZMod r) * (q.2.2.1 + d * q.2.2.2) ∧
        q.2.2.1 + d * q.2.2.2 ≠ 0 ∧ q.2.1 ≠ (u.1 : ZMod r) * q.2.2.2)
    total.card = m * r ^ 2 * (r - 1) ∧ useful.card = m * r * (r - 1) ^ 2 ∧
    ((useful.card : ℚ) / (total.card : ℚ) = ((r : ℚ) - 1) / (r : ℚ) ∧ ((r : ℚ) - 1) / (r : ℚ) = 1 - 1 / (r : ℚ)) ∧
    (∀ (a₁ b₁ a₂ b₂ : ZMod r) (u : Λ),
      a₁ + d * b₁ = (u.1 : ZMod r) * (a₂ + d * b₂) → b₁ ≠ (u.1 : ZMod r) * b₂ →
      d = ((u.1 : ZMod r) * a₂ - a₁) / (b₁ - (u.1 : ZMod r) * b₂) ∧
      ∀ d' : ZMod r, a₁ + d' * b₁ = (u.1 : ZMod r) * (a₂ + d' * b₂) ↔ d' = d) := by
  have hr_prime : Nat.Prime r := Fact.out
  have hcard_r : Fintype.card (ZMod r) = r := ZMod.card r
  have hcard_u : Fintype.card (ZMod r)ˣ = r - 1 := by rw [Fintype.card_units, ZMod.card]
  have hcard_Λ : Fintype.card Λ = Nat.card Λ := (Nat.card_eq_fintype_card (α := Λ)).symm
  let total := Finset.univ.filter (fun q : ZMod r × ZMod r × ZMod r × ZMod r =>
    ∃ u : Λ, q.1 + d * q.2.1 = (u.1 : ZMod r) * (q.2.2.1 + d * q.2.2.2) ∧ q.2.2.1 + d * q.2.2.2 ≠ 0)
  let useful := Finset.univ.filter (fun q : ZMod r × ZMod r × ZMod r × ZMod r =>
    ∃ u : Λ, q.1 + d * q.2.1 = (u.1 : ZMod r) * (q.2.2.1 + d * q.2.2.2) ∧
      q.2.2.1 + d * q.2.2.2 ≠ 0 ∧ q.2.1 ≠ (u.1 : ZMod r) * q.2.2.2)
  have hu_uniq : ∀ (a₁ b₁ a₂ b₂ : ZMod r) (u₁ u₂ : Λ),
      a₁ + d * b₁ = (u₁.1 : ZMod r) * (a₂ + d * b₂) →
      a₁ + d * b₁ = (u₂.1 : ZMod r) * (a₂ + d * b₂) →
      a₂ + d * b₂ ≠ 0 → u₁ = u₂ := by
    intro a₁ b₁ a₂ b₂ u₁ u₂ h1 h2 hnz
    have heq : (u₁.1 : ZMod r) * (a₂ + d * b₂) = (u₂.1 : ZMod r) * (a₂ + d * b₂) := h1.symm.trans h2
    exact Subtype.ext (Units.ext (mul_right_cancel₀ hnz heq))
  have htotal_card : total.card = Nat.card Λ * r ^ 2 * (r - 1) := by
    let e : (Λ × (ZMod r)ˣ × ZMod r × ZMod r) ≃ {q // q ∈ total} :=
      { toFun := fun ⟨u, x₂, b₁, b₂⟩ =>
          ⟨((u.1 : ZMod r) * (x₂ : ZMod r) - d * b₁, b₁, (x₂ : ZMod r) - d * b₂, b₂), by
            simp only [total, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨u, ?_, ?_⟩
            · ring
            · have : (x₂ : ZMod r) - d * b₂ + d * b₂ = (x₂ : ZMod r) := by ring
              rw [this]
              exact Units.ne_zero x₂⟩
        invFun := fun ⟨q, hq⟩ =>
          have hmem : ∃ u : Λ, q.1 + d * q.2.1 = (u.1 : ZMod r) * (q.2.2.1 + d * q.2.2.2) ∧
              q.2.2.1 + d * q.2.2.2 ≠ 0 := (Finset.mem_filter.mp hq).2
          let u := Classical.choose hmem
          have hspec := Classical.choose_spec hmem
          (u, Units.mk0 (q.2.2.1 + d * q.2.2.2) hspec.2, q.2.1, q.2.2.2)
        left_inv := by
          rintro ⟨u, x₂, b₁, b₂⟩
          simp only [Prod.mk.injEq, and_true]
          have hx₂_eq : (x₂ : ZMod r) - d * b₂ + d * b₂ = (x₂ : ZMod r) := by ring
          have hu_eq : Classical.choose (Finset.mem_filter.mp (by
              simp only [total, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨u, by ring, by rw [hx₂_eq]; exact Units.ne_zero x₂⟩ :
              ((u.1 : ZMod r) * (x₂ : ZMod r) - d * b₁, b₁, (x₂ : ZMod r) - d * b₂, b₂) ∈ total)).2 = u := by
            have hspec := Classical.choose_spec (Finset.mem_filter.mp (by
              simp only [total, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨u, by ring, by rw [hx₂_eq]; exact Units.ne_zero x₂⟩ :
              ((u.1 : ZMod r) * (x₂ : ZMod r) - d * b₁, b₁, (x₂ : ZMod r) - d * b₂, b₂) ∈ total)).2
            exact hu_uniq _ _ _ _ _ u hspec.1 (by ring) hspec.2
          refine ⟨hu_eq, Units.ext ?_⟩
          simp [hx₂_eq]
        right_inv := by
          rintro ⟨⟨a₁, b₁, a₂, b₂⟩, hq⟩
          apply Subtype.ext
          have hmem := (Finset.mem_filter.mp hq).2
          have hspec := Classical.choose_spec hmem
          simp only [Units.val_mk0, Prod.mk.injEq, and_true, true_and]
          refine ⟨?_, by ring⟩
          rw [← hspec.1]
          ring }
    have hc := Fintype.card_congr e
    simp only [Fintype.card_coe, Fintype.card_prod, hcard_Λ, hcard_u, hcard_r] at hc
    rw [← hc]
    ring
  have huseful_card : useful.card = Nat.card Λ * r * (r - 1) ^ 2 := by
    let e : (Λ × (ZMod r)ˣ × (ZMod r)ˣ × ZMod r) ≃ {q // q ∈ useful} :=
      { toFun := fun ⟨u, x₂, δ, b₂⟩ =>
          ⟨((u.1 : ZMod r) * (x₂ : ZMod r) - d * ((δ : ZMod r) + (u.1 : ZMod r) * b₂),
            (δ : ZMod r) + (u.1 : ZMod r) * b₂,
            (x₂ : ZMod r) - d * b₂, b₂), by
            simp only [useful, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨u, ?_, ?_, ?_⟩
            · ring
            · have : (x₂ : ZMod r) - d * b₂ + d * b₂ = (x₂ : ZMod r) := by ring
              rw [this]; exact Units.ne_zero x₂
            · intro heq
              have hδ0 : (δ : ZMod r) = 0 := by linear_combination heq
              exact Units.ne_zero δ hδ0⟩
        invFun := fun ⟨q, hq⟩ =>
          have hmem := (Finset.mem_filter.mp hq).2
          let u := Classical.choose hmem
          have hspec := Classical.choose_spec hmem
          (u, Units.mk0 (q.2.2.1 + d * q.2.2.2) hspec.2.1,
            Units.mk0 (q.2.1 - (u.1 : ZMod r) * q.2.2.2) (sub_ne_zero.mpr hspec.2.2), q.2.2.2)
        left_inv := by
          rintro ⟨u, x₂, δ, b₂⟩
          have hx₂_eq : (x₂ : ZMod r) - d * b₂ + d * b₂ = (x₂ : ZMod r) := by ring
          have hu_eq : Classical.choose (Finset.mem_filter.mp (by
              simp only [useful, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨u, by ring, by rw [hx₂_eq]; exact Units.ne_zero x₂,
                fun h => Units.ne_zero δ (by linear_combination h)⟩ :
              ((u.1 : ZMod r) * (x₂ : ZMod r) - d * ((δ : ZMod r) + (u.1 : ZMod r) * b₂),
                (δ : ZMod r) + (u.1 : ZMod r) * b₂, (x₂ : ZMod r) - d * b₂, b₂) ∈ useful)).2 = u := by
            have hspec := Classical.choose_spec (Finset.mem_filter.mp (by
              simp only [useful, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨u, by ring, by rw [hx₂_eq]; exact Units.ne_zero x₂,
                fun h => Units.ne_zero δ (by linear_combination h)⟩ :
              ((u.1 : ZMod r) * (x₂ : ZMod r) - d * ((δ : ZMod r) + (u.1 : ZMod r) * b₂),
                (δ : ZMod r) + (u.1 : ZMod r) * b₂, (x₂ : ZMod r) - d * b₂, b₂) ∈ useful)).2
            exact hu_uniq _ _ _ _ _ u hspec.1 (by ring) hspec.2.1
          simp only [Prod.mk.injEq, and_true]
          refine ⟨hu_eq, Units.ext ?_, Units.ext ?_⟩
          · simp [hx₂_eq]
          · simp only [Units.val_mk0]
            rw [hu_eq]
            ring
        right_inv := by
          rintro ⟨⟨a₁, b₁, a₂, b₂⟩, hq⟩
          apply Subtype.ext
          have hmem := (Finset.mem_filter.mp hq).2
          have hspec := Classical.choose_spec hmem
          simp only [Units.val_mk0, Prod.mk.injEq, and_true]
          refine ⟨?_, by ring, by ring⟩
          have hb : b₁ - (Classical.choose hmem).1 * b₂ + (Classical.choose hmem).1 * b₂ = b₁ := by ring
          rw [hb, ← hspec.1]
          ring }
    have hc := Fintype.card_congr e
    simp only [Fintype.card_coe, Fintype.card_prod, hcard_Λ, hcard_u, hcard_r] at hc
    rw [← hc]
    ring
  have hratio : (useful.card : ℚ) / (total.card : ℚ) = ((r : ℚ) - 1) / (r : ℚ) ∧
      ((r : ℚ) - 1) / (r : ℚ) = 1 - 1 / (r : ℚ) := by
    have hm_pos : 0 < Nat.card Λ := Nat.card_pos
    have hm_ne : (Nat.card Λ : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hm_pos
    have hr_ge2 : 2 ≤ r := hr_prime.two_le
    have hr_ne : (r : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hr_prime.pos
    have hr1_ne : ((r : ℚ) - 1) ≠ 0 := by
      have : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr_ge2
      linarith
    have hsub_cast : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
      exact_mod_cast Nat.cast_sub (Nat.le_of_lt hr_prime.one_lt)
    rw [huseful_card, htotal_card]
    push_cast [hsub_cast]
    constructor
    · field_simp [hm_ne, hr_ne, hr1_ne]
    · field_simp [hr_ne]
  have hrec : ∀ (a₁ b₁ a₂ b₂ : ZMod r) (u : Λ),
      a₁ + d * b₁ = (u.1 : ZMod r) * (a₂ + d * b₂) → b₁ ≠ (u.1 : ZMod r) * b₂ →
      d = ((u.1 : ZMod r) * a₂ - a₁) / (b₁ - (u.1 : ZMod r) * b₂) ∧
      ∀ d' : ZMod r, a₁ + d' * b₁ = (u.1 : ZMod r) * (a₂ + d' * b₂) ↔ d' = d := by
    intro a₁ b₁ a₂ b₂ u hcoll hne
    have hden : b₁ - (u.1 : ZMod r) * b₂ ≠ 0 := sub_ne_zero.mpr hne
    have hlin : d * (b₁ - (u.1 : ZMod r) * b₂) = (u.1 : ZMod r) * a₂ - a₁ := by
      linear_combination hcoll
    have hd_eq : d = ((u.1 : ZMod r) * a₂ - a₁) / (b₁ - (u.1 : ZMod r) * b₂) :=
      (eq_div_iff hden).mpr hlin
    refine ⟨hd_eq, fun d' => ⟨fun h' => ?_, fun h' => h' ▸ hcoll⟩⟩
    have hdiff : (d' - d) * (b₁ - (u.1 : ZMod r) * b₂) = 0 := by
      linear_combination h' - hcoll
    have hd0 : d' - d = 0 := (mul_eq_zero.mp hdiff).resolve_right hden
    exact sub_eq_zero.mp hd0
  exact ⟨htotal_card, huseful_card, hratio, hrec⟩

end RhoAutomorphismExact
