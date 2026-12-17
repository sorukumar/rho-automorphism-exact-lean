/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import RhoAutomorphismExact.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Theorem 1: Automorphism Quotient Cardinality and Cyclic Existence

Proves free action of `Λ ≤ (ZMod r)ˣ` on `(ZMod r) \ {0}`, exact quotient cardinality
`1 + (r - 1) / |Λ|` via Burnside's lemma, and cyclic subgroup existence for every `m ∣ (r - 1)`.
-/

public section

namespace RhoAutomorphismExact

open scoped BigOperators
open Finset

theorem automorphism_quotient_card_proof
    {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ) :
    let m := Nat.card Λ
    0 < m ∧ m ∣ (r - 1) ∧
    (∀ u : Λ, (u : (ZMod r)ˣ) • (0 : ZMod r) = 0) ∧
    (∀ (u : Λ) (x : ZMod r), x ≠ 0 → (u : (ZMod r)ˣ) • x = x → u = 1) ∧
    Nat.card (Quotient (MulAction.orbitRel Λ (ZMod r))) = 1 + (r - 1) / m ∧
    m * (Nat.card (Quotient (MulAction.orbitRel Λ (ZMod r))) - 1) = r - 1 ∧
    (∀ m' : ℕ, 0 < m' → m' ∣ (r - 1) → ∃ Λ' : Subgroup (ZMod r)ˣ, Nat.card Λ' = m') := by
  classical
  have hr_prime : Nat.Prime r := Fact.out
  have hr_pos : 0 < r := hr_prime.pos
  have hcard_units : Nat.card (ZMod r)ˣ = r - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
  have hm_pos : 0 < Nat.card Λ := Nat.card_pos
  have hm_dvd : Nat.card Λ ∣ r - 1 := by
    rw [← hcard_units]
    exact Subgroup.card_subgroup_dvd_card Λ
  have hfix0 : ∀ u : Λ, (u : (ZMod r)ˣ) • (0 : ZMod r) = 0 := by
    intro u
    simp
  have hfree : ∀ (u : Λ) (x : ZMod r), x ≠ 0 → (u : (ZMod r)ˣ) • x = x → u = 1 := by
    intro u x hx hux
    have hmul : (u.1 : ZMod r) * x = 1 * x := by simpa [Units.smul_def] using hux
    have h1 : (u.1 : ZMod r) = 1 := mul_right_cancel₀ hx hmul
    exact Subtype.ext (Units.ext h1)
  have hquot : Nat.card (Quotient (MulAction.orbitRel Λ (ZMod r))) = 1 + (r - 1) / Nat.card Λ := by
    have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group Λ (ZMod r)
    have hfix_one : Fintype.card (MulAction.fixedBy (ZMod r) (1 : Λ)) = r := by
      have heq : ∀ x : ZMod r, x ∈ MulAction.fixedBy (ZMod r) (1 : Λ) ↔ True := by
        intro x; simp
      have hcard_eq : Fintype.card (MulAction.fixedBy (ZMod r) (1 : Λ)) = Fintype.card (ZMod r) :=
        Fintype.card_congr ⟨fun x => x.1, fun x => ⟨x, (heq x).mpr trivial⟩, fun _ => rfl, fun _ => rfl⟩
      rw [hcard_eq, ZMod.card]
    have hfix_ne : ∀ u : Λ, u ≠ 1 → Fintype.card (MulAction.fixedBy (ZMod r) u) = 1 := by
      intro u hu
      have heq : ∀ x : ZMod r, x ∈ MulAction.fixedBy (ZMod r) u ↔ x = 0 := by
        intro x
        simp only [MulAction.mem_fixedBy]
        constructor
        · intro hx
          by_contra hne
          exact hu (hfree u x hne hx)
        · intro hx
          subst hx
          exact hfix0 u
      have hcard_eq : Fintype.card (MulAction.fixedBy (ZMod r) u) = Fintype.card Unit :=
        Fintype.card_congr ⟨fun _ => (), fun _ => ⟨0, (heq 0).mpr rfl⟩,
          fun x => Subtype.ext ((heq x.1).mp x.2).symm, fun _ => rfl⟩
      rw [hcard_eq, Fintype.card_unit]
    have hsum : ∑ u : Λ, Fintype.card (MulAction.fixedBy (ZMod r) u) = r + (Fintype.card Λ - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Λ)), hfix_one]
      have hrest : ∑ u ∈ Finset.univ.erase (1 : Λ), Fintype.card (MulAction.fixedBy (ZMod r) u) =
          Fintype.card Λ - 1 := by
        calc ∑ u ∈ Finset.univ.erase (1 : Λ), Fintype.card (MulAction.fixedBy (ZMod r) u)
            = ∑ _u ∈ Finset.univ.erase (1 : Λ), 1 :=
              Finset.sum_congr rfl (fun u hu => hfix_ne u (Finset.ne_of_mem_erase hu))
          _ = (Finset.univ.erase (1 : Λ)).card := by simp
          _ = Fintype.card Λ - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      rw [hrest]
    rw [hsum] at hburn
    have hcard_Λ : Fintype.card Λ = Nat.card Λ := (Nat.card_eq_fintype_card (α := Λ)).symm
    have hcard_Q : Fintype.card (Quotient (MulAction.orbitRel Λ (ZMod r))) =
        Nat.card (Quotient (MulAction.orbitRel Λ (ZMod r))) :=
      (Nat.card_eq_fintype_card (α := Quotient (MulAction.orbitRel Λ (ZMod r)))).symm
    rw [hcard_Λ, hcard_Q] at hburn
    have hdiv : (1 + (r - 1) / Nat.card Λ) * Nat.card Λ = r + (Nat.card Λ - 1) := by
      rw [add_mul, one_mul, Nat.div_mul_cancel hm_dvd]
      omega
    have hmul_eq : Nat.card (Quotient (MulAction.orbitRel Λ (ZMod r))) * Nat.card Λ =
        (1 + (r - 1) / Nat.card Λ) * Nat.card Λ := by
      omega
    exact Nat.eq_of_mul_eq_mul_right hm_pos hmul_eq
  have hmul_sub : Nat.card Λ * (Nat.card (Quotient (MulAction.orbitRel Λ (ZMod r))) - 1) = r - 1 := by
    rw [hquot, Nat.add_sub_cancel_left]
    exact Nat.mul_div_cancel' hm_dvd
  have hexists : ∀ m' : ℕ, 0 < m' → m' ∣ (r - 1) → ∃ Λ' : Subgroup (ZMod r)ˣ, Nat.card Λ' = m' := by
    intro m' hm'_pos hm'_dvd
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
    have hord_g : orderOf g = r - 1 := by
      rw [← hcard_units]
      exact orderOf_eq_card_of_forall_mem_zpowers hg
    let k := (r - 1) / m'
    refine ⟨Subgroup.zpowers (g ^ k), ?_⟩
    rw [Nat.card_zpowers, orderOf_pow, hord_g]
    have hk_mul : m' * k = r - 1 := Nat.mul_div_cancel' hm'_dvd
    have hk_dvd : k ∣ r - 1 := ⟨m', by rw [mul_comm]; exact hk_mul.symm⟩
    have hk_pos : 0 < k := by
      have hr1_pos : 0 < r - 1 := Nat.sub_pos_of_lt hr_prime.one_lt
      exact Nat.pos_of_ne_zero (fun hk0 => by rw [hk0, mul_zero] at hk_mul; omega)
    rw [Nat.gcd_eq_right hk_dvd]
    exact Nat.div_eq_of_eq_mul_left hk_pos hk_mul.symm
  exact ⟨hm_pos, hm_dvd, hfix0, hfree, hquot, hmul_sub, hexists⟩

end RhoAutomorphismExact
