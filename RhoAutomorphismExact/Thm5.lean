/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import RhoAutomorphismExact.Defs

/-!
# Theorem 5: Exact Affine Walk Unrolling and Universal Fruitless-Cycle Criterion

Proves exact unrolling of `x_{t+1} = λ_t (x_t + R_{i_t})` over any commutative ring `R`, the exact
iff characterization of universal fruitless `L`-cycles, `(a_L, b_L) = (a_0, b_0)` degeneracy, and
ring-homomorphism descent.
-/

public section

namespace RhoAutomorphismExact

open scoped BigOperators
open Finset

private lemma suffixProd_succ_castSucc {R : Type*} [CommRing R] {L : ℕ}
    (lam : Fin (L + 1) → R) (t : Fin L) :
    suffixProd lam t.castSucc =
      suffixProd (fun s : Fin L => lam s.castSucc) t * lam ⟨L, Nat.lt_succ_self L⟩ := by
  unfold suffixProd
  have hmem : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) ∈
      Finset.univ.filter (fun s : Fin (L + 1) => t.castSucc ≤ s) := by
    simp [Fin.le_def]
  rw [← Finset.mul_prod_erase _ _ hmem, mul_comm]
  congr 1
  symm
  refine Finset.prod_bij (fun s _ => s.castSucc) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    refine ⟨?_, ?_⟩
    · intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
    · exact Fin.castSucc_le_castSucc_iff.mpr hs
  · intro s₁ _ s₂ _ h
    exact Fin.castSucc_injective L h
  · intro s hs
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hlt : s.val < L := by
      have hne : s.val ≠ L := fun hv => hs.1 (Fin.ext hv)
      omega
    refine ⟨⟨s.val, hlt⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.le_def.mpr (Fin.le_def.mp hs.2)
  · intro _ _; rfl

private lemma suffixProd_succ_last {R : Type*} [CommRing R] {L : ℕ} (lam : Fin (L + 1) → R) :
    suffixProd lam ⟨L, Nat.lt_succ_self L⟩ = lam ⟨L, Nat.lt_succ_self L⟩ := by
  unfold suffixProd
  have hfilt : Finset.univ.filter (fun s : Fin (L + 1) => (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) ≤ s) =
      {⟨L, Nat.lt_succ_self L⟩} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
    omega
  rw [hfilt, Finset.prod_singleton]

private lemma stepWeight_succ {R : Type*} [CommRing R] {L k : ℕ}
    (lam : Fin (L + 1) → R) (idx : Fin (L + 1) → Fin k) (j : Fin k) :
    stepWeight lam idx j =
      stepWeight (fun t : Fin L => lam t.castSucc) (fun t : Fin L => idx t.castSucc) j *
        lam ⟨L, Nat.lt_succ_self L⟩ +
      (if idx ⟨L, Nat.lt_succ_self L⟩ = j then lam ⟨L, Nat.lt_succ_self L⟩ else 0) := by
  unfold stepWeight
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ.filter (fun t : Fin (L + 1) => idx t = j))
    (p := fun t : Fin (L + 1) => t = ⟨L, Nat.lt_succ_self L⟩)]
  rw [add_comm]
  congr 1
  · symm
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun t _ => t.castSucc) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      refine ⟨ht, ?_⟩
      intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
    · intro t₁ _ t₂ _ h
      exact Fin.castSucc_injective L h
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hlt : t.val < L := by
        have hne : t.val ≠ L := fun hv => ht.2 (Fin.ext hv)
        omega
      refine ⟨⟨t.val, hlt⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ht.1
    · intro t _
      exact (suffixProd_succ_castSucc lam t).symm
  · by_cases hj : idx ⟨L, Nat.lt_succ_self L⟩ = j
    · simp only [hj, ↓reduceIte]
      have hfilt : (Finset.univ.filter (fun t : Fin (L + 1) => idx t = j)).filter
          (fun t : Fin (L + 1) => t = ⟨L, Nat.lt_succ_self L⟩) = {⟨L, Nat.lt_succ_self L⟩} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hj, h⟩⟩
      rw [hfilt, Finset.sum_singleton, suffixProd_succ_last]
    · simp only [hj, ↓reduceIte]
      have hfilt : (Finset.univ.filter (fun t : Fin (L + 1) => idx t = j)).filter
          (fun t : Fin (L + 1) => t = ⟨L, Nat.lt_succ_self L⟩) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h1, rfl⟩
        exact hj h1
      rw [hfilt, Finset.sum_empty]

theorem affine_walk_unrolling_and_fruitless_criterion_proof
    {R : Type*} [CommRing R] {L k : ℕ} (lam : Fin L → R) (idx : Fin L → Fin k) :
    (∀ (Radd : Fin k → R) (x₀ : R),
      walkEval Radd lam idx x₀ = (∏ t : Fin L, lam t) * x₀ + ∑ j : Fin k, stepWeight lam idx j * Radd j) ∧
    ((∀ (x₀ : R) (Radd : Fin k → R), walkEval Radd lam idx x₀ = x₀) ↔
      ((∏ t : Fin L, lam t) = 1 ∧ ∀ j : Fin k, stepWeight lam idx j = 0)) ∧
    (((∏ t : Fin L, lam t) = 1 ∧ ∀ j : Fin k, stepWeight lam idx j = 0) →
      ∀ (a₀ b₀ : R) (c e : Fin k → R), walkEval c lam idx a₀ = a₀ ∧ walkEval e lam idx b₀ = b₀) ∧
    (∀ {S : Type*} [CommRing S] (φ : R →+* S),
      ((∏ t : Fin L, lam t) = 1 ∧ ∀ j : Fin k, stepWeight lam idx j = 0) →
      (∏ t : Fin L, φ (lam t)) = 1 ∧ ∀ j : Fin k, stepWeight (fun t => φ (lam t)) idx j = 0) := by
  have hunroll : ∀ {L' : ℕ} (lam' : Fin L' → R) (idx' : Fin L' → Fin k) (Radd : Fin k → R) (x₀ : R),
      walkEval Radd lam' idx' x₀ = (∏ t : Fin L', lam' t) * x₀ + ∑ j : Fin k, stepWeight lam' idx' j * Radd j := by
    intro L'
    induction L' with
    | zero =>
        intro lam' idx' Radd x₀
        simp [walkEval, stepWeight]
    | succ n ih =>
        intro lam' idx' Radd x₀
        rw [walkEval, ih]
        have hprod : ∏ t : Fin (n + 1), lam' t =
            (∏ t : Fin n, lam' t.castSucc) * lam' ⟨n, Nat.lt_succ_self n⟩ :=
          Fin.prod_univ_castSucc lam'
        rw [hprod]
        have hsum_step : ∑ j : Fin k, stepWeight lam' idx' j * Radd j =
            lam' ⟨n, Nat.lt_succ_self n⟩ *
              (∑ j : Fin k, stepWeight (fun t : Fin n => lam' t.castSucc)
                (fun t : Fin n => idx' t.castSucc) j * Radd j) +
            lam' ⟨n, Nat.lt_succ_self n⟩ * Radd (idx' ⟨n, Nat.lt_succ_self n⟩) := by
          simp_rw [stepWeight_succ, add_mul, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
          · simp [ite_mul, zero_mul]
        rw [hsum_step]
        ring
  have hiff : (∀ (x₀ : R) (Radd : Fin k → R), walkEval Radd lam idx x₀ = x₀) ↔
      ((∏ t : Fin L, lam t) = 1 ∧ ∀ j : Fin k, stepWeight lam idx j = 0) := by
    constructor
    · intro hall
      have hprod1 : (∏ t : Fin L, lam t) = 1 := by
        have h1 := hall 1 (fun _ => 0)
        rw [hunroll] at h1
        simpa using h1
      refine ⟨hprod1, fun j => ?_⟩
      classical
      have hj := hall 0 (fun j' => if j' = j then 1 else 0)
      rw [hunroll] at hj
      simpa [mul_ite] using hj
    · rintro ⟨hprod1, hwt0⟩ x₀ Radd
      rw [hunroll, hprod1, one_mul]
      simp [hwt0]
  have hab : ((∏ t : Fin L, lam t) = 1 ∧ ∀ j : Fin k, stepWeight lam idx j = 0) →
      ∀ (a₀ b₀ : R) (c e : Fin k → R), walkEval c lam idx a₀ = a₀ ∧ walkEval e lam idx b₀ = b₀ := by
    intro h a₀ b₀ c e
    have hall := hiff.mpr h
    exact ⟨hall a₀ c, hall b₀ e⟩
  refine ⟨hunroll lam idx, hiff, hab, ?_⟩
  intro S _ φ ⟨hprod1, hwt0⟩
  constructor
  · rw [← map_prod, hprod1, map_one]
  · intro j
    have hsw : stepWeight (fun t => φ (lam t)) idx j = φ (stepWeight lam idx j) := by
      unfold stepWeight suffixProd
      rw [map_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [map_prod]
    rw [hsw, hwt0 j, map_zero]

end RhoAutomorphismExact
