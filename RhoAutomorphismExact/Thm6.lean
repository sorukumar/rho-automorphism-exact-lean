/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import RhoAutomorphismExact.Defs
import RhoAutomorphismExact.Thm5
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Theorem 6: Universal Cyclotomic Fruitless-Cycle Obstruction Theorem (`m ∈ {2, 4, 6}`)

Classifies all universal fruitless 2-cycles and 3-cycles in `ℤ`, `GaussianInt`, and Eisenstein
`ℤ[ω]`, proves all-odd-length impossibility for `m ∈ {2, 4}` via `ℤ → ZMod 2` and
`ℤ[i]/(1 + i) ≅ ZMod 2`, computes exact canonical-closure fresh-step probabilities `1 / (mk)` and
`1 / (18 k^2)`, and exhibits the universal primitive 4-cycle witness `(1, -1, 1, -1)` on
`(j₀, j₁, j₀, j₁)`.
-/

public section

namespace RhoAutomorphismExact

open scoped BigOperators
open Finset

private lemma suffixProd_fin2_0 {R : Type*} [CommRing R] (lam : Fin 2 → R) :
    suffixProd lam 0 = lam 0 * lam 1 := by
  unfold suffixProd
  have h : Finset.univ.filter (fun s : Fin 2 => (0 : Fin 2) ≤ s) = {0, 1} := by decide
  rw [h, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]

private lemma suffixProd_fin2_1 {R : Type*} [CommRing R] (lam : Fin 2 → R) :
    suffixProd lam 1 = lam 1 := by
  unfold suffixProd
  have h : Finset.univ.filter (fun s : Fin 2 => (1 : Fin 2) ≤ s) = {1} := by decide
  rw [h, Finset.prod_singleton]

private lemma stepWeight_fin2 {R : Type*} [CommRing R] {k : ℕ}
    (lam : Fin 2 → R) (idx : Fin 2 → Fin k) (j : Fin k) :
    stepWeight lam idx j =
      (if idx 0 = j then lam 0 * lam 1 else 0) + (if idx 1 = j then lam 1 else 0) := by
  unfold stepWeight
  rw [Finset.sum_filter, Fin.sum_univ_two, suffixProd_fin2_0, suffixProd_fin2_1]

private lemma eisenSuffixProd_fin2_0 (lam : Fin 2 → ℤ × ℤ) :
    eisenSuffixProd lam 0 = eisenMul (lam 0) (lam 1) := by
  have h : ((List.finRange 2).filter (fun s => decide ((0 : Fin 2) ≤ s))) = [0, 1] := by decide
  unfold eisenSuffixProd
  rw [h]
  simp [eisenListProd, eisenMul]

private lemma eisenSuffixProd_fin2_1 (lam : Fin 2 → ℤ × ℤ) :
    eisenSuffixProd lam 1 = lam 1 := by
  have h : ((List.finRange 2).filter (fun s => decide ((1 : Fin 2) ≤ s))) = [1] := by decide
  unfold eisenSuffixProd
  rw [h]
  simp [eisenListProd, eisenMul]

private lemma eisenStepWeight_fin2 {k : ℕ} (lam : Fin 2 → ℤ × ℤ) (idx : Fin 2 → Fin k) (j : Fin k) :
    eisenStepWeight lam idx j =
      (if idx 0 = j then eisenMul (lam 0) (lam 1) else (0, 0)) +
      (if idx 1 = j then lam 1 else (0, 0)) := by
  unfold eisenStepWeight
  rw [Finset.sum_filter, Fin.sum_univ_two, eisenSuffixProd_fin2_0, eisenSuffixProd_fin2_1]
  rfl

private lemma eisenSuffixProd_fin3_0 (lam : Fin 3 → ℤ × ℤ) :
    eisenSuffixProd lam 0 = eisenListProd [lam 0, lam 1, lam 2] := by
  have h : ((List.finRange 3).filter (fun s => decide ((0 : Fin 3) ≤ s))) = [0, 1, 2] := by decide
  unfold eisenSuffixProd
  rw [h]
  rfl

private lemma eisenSuffixProd_fin3_1 (lam : Fin 3 → ℤ × ℤ) :
    eisenSuffixProd lam 1 = eisenMul (lam 1) (lam 2) := by
  have h : ((List.finRange 3).filter (fun s => decide ((1 : Fin 3) ≤ s))) = [1, 2] := by decide
  unfold eisenSuffixProd
  rw [h]
  simp [eisenListProd, eisenMul]

private lemma eisenSuffixProd_fin3_2 (lam : Fin 3 → ℤ × ℤ) :
    eisenSuffixProd lam 2 = lam 2 := by
  have h : ((List.finRange 3).filter (fun s => decide ((2 : Fin 3) ≤ s))) = [2] := by decide
  unfold eisenSuffixProd
  rw [h]
  simp [eisenListProd, eisenMul]

private lemma eisenStepWeight_fin3 {k : ℕ} (lam : Fin 3 → ℤ × ℤ) (idx : Fin 3 → Fin k) (j : Fin k) :
    eisenStepWeight lam idx j =
      (if idx 0 = j then eisenListProd [lam 0, lam 1, lam 2] else (0, 0)) +
      (if idx 1 = j then eisenMul (lam 1) (lam 2) else (0, 0)) +
      (if idx 2 = j then lam 2 else (0, 0)) := by
  unfold eisenStepWeight
  rw [Finset.sum_filter, Fin.sum_univ_three, eisenSuffixProd_fin3_0, eisenSuffixProd_fin3_1,
    eisenSuffixProd_fin3_2]
  rfl

private lemma eisen_len2_class :
    ∀ u₀ u₁ : Fin 6,
      (eisenListProd [eisenUnit u₀, eisenUnit u₁] = (1, 0) ∧
        eisenMul (eisenUnit u₀) (eisenUnit u₁) + eisenUnit u₁ = (0, 0)) ↔
      (u₀ = 3 ∧ u₁ = 3) := by decide

private lemma eisen_len3_class :
    ∀ u₀ u₁ u₂ : Fin 6,
      (eisenListProd [eisenUnit u₀, eisenUnit u₁, eisenUnit u₂] = (1, 0) ∧
        eisenListProd [eisenUnit u₀, eisenUnit u₁, eisenUnit u₂] +
          eisenMul (eisenUnit u₁) (eisenUnit u₂) + eisenUnit u₂ = (0, 0)) ↔
      ((u₀ = 2 ∧ u₁ = 2 ∧ u₂ = 2) ∨ (u₀ = 4 ∧ u₁ = 4 ∧ u₂ = 4)) := by decide

private lemma eisenUnit_ne_zero : ∀ u : Fin 6, eisenUnit u ≠ (0, 0) := by decide

private lemma eisenMul_unit_ne_zero : ∀ u v : Fin 6, eisenMul (eisenUnit u) (eisenUnit v) ≠ (0, 0) := by decide

private def gaussianMod2Hom : GaussianInt →+* ZMod 2 where
  toFun z := (z.re : ZMod 2) + (z.im : ZMod 2)
  map_one' := by simp
  map_mul' x y := by
    change ((x.re * y.re + (-1) * x.im * y.im : ℤ) : ZMod 2) +
        ((x.re * y.im + x.im * y.re : ℤ) : ZMod 2) =
      ((x.re : ZMod 2) + (x.im : ZMod 2)) * ((y.re : ZMod 2) + (y.im : ZMod 2))
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination -((x.im : ZMod 2) * (y.im : ZMod 2)) * h2
  map_zero' := by simp
  map_add' x y := by
    change ((x.re + y.re : ℤ) : ZMod 2) + ((x.im + y.im : ℤ) : ZMod 2) = _
    push_cast
    ring

private lemma odd_impossible_via_mod2 {R : Type*} [CommRing R] (φ : R →+* ZMod 2)
    {L k : ℕ} (hL : Odd L) (lam : Fin L → R) (idx : Fin L → Fin k)
    (hunit : ∀ t : Fin L, φ (lam t) = 1) :
    ¬(∀ j : Fin k, stepWeight lam idx j = 0) := by
  intro hwt
  have hsuf : ∀ t : Fin L, φ (suffixProd lam t) = 1 := by
    intro t
    unfold suffixProd
    rw [map_prod]
    exact Finset.prod_eq_one (fun s _ => hunit s)
  have hcard_zero : ∀ j : Fin k, ((Finset.univ.filter (fun t : Fin L => idx t = j)).card : ZMod 2) = 0 := by
    intro j
    have h0 : φ (stepWeight lam idx j) = 0 := by rw [hwt j, map_zero]
    unfold stepWeight at h0
    rw [map_sum] at h0
    have h1 : ∑ t ∈ Finset.univ.filter (fun t : Fin L => idx t = j), φ (suffixProd lam t) =
        ((Finset.univ.filter (fun t : Fin L => idx t = j)).card : ZMod 2) := by
      simp [hsuf]
    rw [h1] at h0
    exact h0
  have hsum_zero : (∑ j : Fin k, ((Finset.univ.filter (fun t : Fin L => idx t = j)).card : ZMod 2)) = 0 :=
    Finset.sum_eq_zero (fun j _ => hcard_zero j)
  have hsum_card : ∑ j : Fin k, (Finset.univ.filter (fun t : Fin L => idx t = j)).card = L := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := idx) (s := (Finset.univ : Finset (Fin L))) (t := (Finset.univ : Finset (Fin k)))
      (fun _ _ => Finset.mem_univ _)
    simpa using h.symm
  have hL_zero : (L : ZMod 2) = 0 := by
    rw [← hsum_card, Nat.cast_sum]
    exact hsum_zero
  rcases hL with ⟨m, rfl⟩
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h1 : (1 : ZMod 2) = 0 := by
    have hcast : ((2 * m + 1 : ℕ) : ZMod 2) = (2 : ZMod 2) * (m : ZMod 2) + 1 := by push_cast; ring
    rw [hcast, h2, zero_mul, zero_add] at hL_zero
    exact hL_zero
  exact one_ne_zero h1

private lemma lam4_suffixProds {R : Type*} [CommRing R] :
    let lam4 : Fin 4 → R := ![1, -1, 1, -1]
    suffixProd lam4 0 = 1 ∧ suffixProd lam4 1 = 1 ∧ suffixProd lam4 2 = -1 ∧ suffixProd lam4 3 = -1 := by
  intro lam4
  have h0 : Finset.univ.filter (fun s : Fin 4 => (0 : Fin 4) ≤ s) = {0, 1, 2, 3} := by decide
  have h1 : Finset.univ.filter (fun s : Fin 4 => (1 : Fin 4) ≤ s) = {1, 2, 3} := by decide
  have h2 : Finset.univ.filter (fun s : Fin 4 => (2 : Fin 4) ≤ s) = {2, 3} := by decide
  have h3 : Finset.univ.filter (fun s : Fin 4 => (3 : Fin 4) ≤ s) = {3} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold suffixProd; rw [h0]; simp [lam4]
  · unfold suffixProd; rw [h1]; simp [lam4]
  · unfold suffixProd; rw [h2]; simp [lam4]
  · unfold suffixProd; rw [h3]; simp [lam4]

open Classical in
theorem fruitless_short_cycle_classification_proof
    {k : ℕ} (hk : 1 ≤ k) :
    (∀ (a : Fin 2 → Fin 2) (idx : Fin 2 → Fin k),
      ((∏ t : Fin 2, unit2 (a t)) = 1 ∧ ∀ j, stepWeight (unit2 ∘ a) idx j = 0) ↔ (a 0 = 1 ∧ a 1 = 1 ∧ idx 0 = idx 1)) ∧
    (∀ (a : Fin 2 → Fin 4) (idx : Fin 2 → Fin k),
      ((∏ t : Fin 2, unit4 (a t)) = 1 ∧ ∀ j, stepWeight (unit4 ∘ a) idx j = 0) ↔ (a 0 = 2 ∧ a 1 = 2 ∧ idx 0 = idx 1)) ∧
    (∀ (a : Fin 2 → Fin 6) (idx : Fin 2 → Fin k),
      (eisenListProd [eisenUnit (a 0), eisenUnit (a 1)] = (1, 0) ∧
        ∀ j, eisenStepWeight (eisenUnit ∘ a) idx j = (0, 0)) ↔ (a 0 = 3 ∧ a 1 = 3 ∧ idx 0 = idx 1)) ∧
    (∀ i₀ : Fin k,
      ((Finset.univ.filter (fun p : Fin 2 × Fin k => ∃ u₁ : Fin 2,
          (∏ t : Fin 2, unit2 (![p.1, u₁] t)) = 1 ∧ ∀ j, stepWeight (unit2 ∘ ![p.1, u₁]) ![i₀, p.2] j = 0)).card : ℚ) /
        (2 * (k : ℚ)) = 1 / (2 * (k : ℚ)) ∧
      ((Finset.univ.filter (fun p : Fin 4 × Fin k => ∃ u₁ : Fin 4,
          (∏ t : Fin 2, unit4 (![p.1, u₁] t)) = 1 ∧ ∀ j, stepWeight (unit4 ∘ ![p.1, u₁]) ![i₀, p.2] j = 0)).card : ℚ) /
        (4 * (k : ℚ)) = 1 / (4 * (k : ℚ)) ∧
      ((Finset.univ.filter (fun p : Fin 6 × Fin k => ∃ u₁ : Fin 6,
          eisenListProd [eisenUnit p.1, eisenUnit u₁] = (1, 0) ∧
          ∀ j, eisenStepWeight (eisenUnit ∘ ![p.1, u₁]) ![i₀, p.2] j = (0, 0))).card : ℚ) /
        (6 * (k : ℚ)) = 1 / (6 * (k : ℚ))) ∧
    (∀ {L : ℕ}, Odd L → ∀ (a : Fin L → Fin 2) (idx : Fin L → Fin k),
      ¬((∏ t : Fin L, unit2 (a t)) = 1 ∧ ∀ j, stepWeight (unit2 ∘ a) idx j = 0)) ∧
    (∀ {L : ℕ}, Odd L → ∀ (a : Fin L → Fin 4) (idx : Fin L → Fin k),
      ¬((∏ t : Fin L, unit4 (a t)) = 1 ∧ ∀ j, stepWeight (unit4 ∘ a) idx j = 0)) ∧
    (∀ (a : Fin 3 → Fin 6) (idx : Fin 3 → Fin k),
      (eisenListProd [eisenUnit (a 0), eisenUnit (a 1), eisenUnit (a 2)] = (1, 0) ∧
        ∀ j, eisenStepWeight (eisenUnit ∘ a) idx j = (0, 0)) ↔
        (((a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2) ∨ (a 0 = 4 ∧ a 1 = 4 ∧ a 2 = 4)) ∧ idx 0 = idx 1 ∧ idx 1 = idx 2)) ∧
    (∀ i₀ : Fin k,
      ((Finset.univ.filter (fun p : (Fin 6 × Fin k) × (Fin 6 × Fin k) => ∃ u₂ : Fin 6,
          eisenListProd [eisenUnit p.1.1, eisenUnit p.2.1, eisenUnit u₂] = (1, 0) ∧
          ∀ j, eisenStepWeight (eisenUnit ∘ ![p.1.1, p.2.1, u₂]) ![i₀, p.1.2, p.2.2] j = (0, 0))).card : ℚ) /
        ((6 * (k : ℚ)) ^ 2) = 1 / (18 * (k : ℚ) ^ 2)) ∧
    (∀ {R : Type*} [CommRing R] (ω x₀ r₀ : R), ω ^ 2 + ω + 1 = 0 →
      ((-1 : R) * (x₀ + r₀) + r₀ = -x₀) ∧ (ω * (ω * (x₀ + r₀) + r₀) + r₀ = ω ^ 2 * x₀) ∧
      (ω ^ 2 * (ω ^ 2 * (x₀ + r₀) + r₀) + r₀ = ω * x₀) ∧
      ∀ (x y : ℤ × ℤ), eisenEval ω (eisenMul x y) = eisenEval ω x * eisenEval ω y) ∧
    (∀ {R : Type*} [CommRing R] (j₀ j₁ : Fin k), j₀ ≠ j₁ →
      let lam4 : Fin 4 → R := ![1, -1, 1, -1]; let idx4 : Fin 4 → Fin k := ![j₀, j₁, j₀, j₁]
      (∏ t : Fin 4, lam4 t) = 1 ∧ (∀ j, stepWeight lam4 idx4 j = 0) ∧
      (∀ (x₀ : R) (Radd : Fin k → R), walkEval Radd lam4 idx4 x₀ = x₀) ∧
      ((1 : R) + 1 ≠ 0 → ∃ (x₀ : R) (Radd : Fin k → R), walkEval Radd (![1, -1] : Fin 2 → R) ![j₀, j₁] x₀ ≠ x₀)) := by
  have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  -- Part 1: L = 2 for m = 2
  have h2_m2 : ∀ (a : Fin 2 → Fin 2) (idx : Fin 2 → Fin k),
      ((∏ t : Fin 2, unit2 (a t)) = 1 ∧ ∀ j, stepWeight (unit2 ∘ a) idx j = 0) ↔ (a 0 = 1 ∧ a 1 = 1 ∧ idx 0 = idx 1) := by
    intro a idx
    constructor
    · rintro ⟨hprod, hwt⟩
      rw [Fin.prod_univ_two] at hprod
      have hidx : idx 0 = idx 1 := by
        by_contra hne
        have hne' : idx 1 ≠ idx 0 := fun h => hne h.symm
        have h0 := hwt (idx 0)
        rw [stepWeight_fin2] at h0
        simp only [Function.comp_apply, ↓reduceIte, hne'] at h0
        rw [hprod] at h0
        omega
      have h0 := hwt (idx 0)
      rw [stepWeight_fin2] at h0
      simp only [Function.comp_apply, ↓reduceIte, hidx] at h0
      rw [hprod] at h0
      have ha1 : unit2 (a 1) = -1 := by omega
      have ha0 : unit2 (a 0) = -1 := by rw [ha1] at hprod; omega
      have h1_eq : a 1 = 1 := by
        rcases eq_or_ne (a 1) 1 with heq | hne
        · exact heq
        · exfalso; revert ha1 hne; generalize a 1 = x; fin_cases x <;> decide
      have h0_eq : a 0 = 1 := by
        rcases eq_or_ne (a 0) 1 with heq | hne
        · exact heq
        · exfalso; revert ha0 hne; generalize a 0 = x; fin_cases x <;> decide
      exact ⟨h0_eq, h1_eq, hidx⟩
    · rintro ⟨h0, h1, hidx⟩
      constructor
      · rw [Fin.prod_univ_two, h0, h1]; decide
      · intro j
        rw [stepWeight_fin2]
        simp only [Function.comp_apply, h0, h1, hidx, unit2]
        split_ifs <;> norm_num
  -- Part 2: L = 2 for m = 4
  have h2_m4 : ∀ (a : Fin 2 → Fin 4) (idx : Fin 2 → Fin k),
      ((∏ t : Fin 2, unit4 (a t)) = 1 ∧ ∀ j, stepWeight (unit4 ∘ a) idx j = 0) ↔ (a 0 = 2 ∧ a 1 = 2 ∧ idx 0 = idx 1) := by
    intro a idx
    constructor
    · rintro ⟨hprod, hwt⟩
      rw [Fin.prod_univ_two] at hprod
      have hidx : idx 0 = idx 1 := by
        by_contra hne
        have hne' : idx 1 ≠ idx 0 := fun h => hne h.symm
        have h0 := hwt (idx 0)
        rw [stepWeight_fin2] at h0
        simp only [Function.comp_apply, ↓reduceIte, hne'] at h0
        rw [hprod, add_zero] at h0
        exact one_ne_zero h0
      have h0 := hwt (idx 0)
      rw [stepWeight_fin2] at h0
      simp only [Function.comp_apply, ↓reduceIte, hidx] at h0
      rw [hprod] at h0
      have ha1 : unit4 (a 1) = -1 := eq_neg_of_add_eq_zero_right h0
      have ha0 : unit4 (a 0) = -1 := by
        rw [ha1] at hprod
        have : -unit4 (a 0) = 1 := by simpa using hprod
        exact neg_eq_iff_eq_neg.mp this
      have h1_eq : a 1 = 2 := by
        rcases eq_or_ne (a 1) 2 with heq | hne
        · exact heq
        · exfalso; revert ha1 hne; generalize a 1 = x; fin_cases x <;> decide
      have h0_eq : a 0 = 2 := by
        rcases eq_or_ne (a 0) 2 with heq | hne
        · exact heq
        · exfalso; revert ha0 hne; generalize a 0 = x; fin_cases x <;> decide
      exact ⟨h0_eq, h1_eq, hidx⟩
    · rintro ⟨h0, h1, hidx⟩
      constructor
      · rw [Fin.prod_univ_two, h0, h1]; decide
      · intro j
        rw [stepWeight_fin2]
        simp only [Function.comp_apply, h0, h1, hidx, unit4]
        split_ifs <;> decide
  -- Part 3: L = 2 for m = 6
  have h2_m6 : ∀ (a : Fin 2 → Fin 6) (idx : Fin 2 → Fin k),
      (eisenListProd [eisenUnit (a 0), eisenUnit (a 1)] = (1, 0) ∧
        ∀ j, eisenStepWeight (eisenUnit ∘ a) idx j = (0, 0)) ↔ (a 0 = 3 ∧ a 1 = 3 ∧ idx 0 = idx 1) := by
    intro a idx
    constructor
    · rintro ⟨hprod, hwt⟩
      have hmul : eisenMul (eisenUnit (a 0)) (eisenUnit (a 1)) = (1, 0) := by
        simpa [eisenListProd, eisenMul] using hprod
      have hidx : idx 0 = idx 1 := by
        by_contra hne
        have hne' : idx 1 ≠ idx 0 := fun h => hne h.symm
        have h0 := hwt (idx 0)
        rw [eisenStepWeight_fin2] at h0
        simp only [Function.comp_apply, ↓reduceIte, hne'] at h0
        rw [hmul] at h0
        exact (by decide : ((1 : ℤ), (0 : ℤ)) + (0, 0) ≠ (0, 0)) h0
      have h0 := hwt (idx 0)
      rw [eisenStepWeight_fin2] at h0
      simp only [Function.comp_apply, ↓reduceIte, hidx] at h0
      have hpair := (eisen_len2_class (a 0) (a 1)).mp ⟨hprod, h0⟩
      exact ⟨hpair.1, hpair.2, hidx⟩
    · rintro ⟨h0, h1, hidx⟩
      constructor
      · rw [h0, h1]; decide
      · intro j
        rw [eisenStepWeight_fin2]
        simp only [Function.comp_apply, h0, h1, hidx]
        split_ifs <;> decide
  -- Part 4: Fresh-step L = 2 probabilities
  have hprob2 : ∀ i₀ : Fin k,
      ((Finset.univ.filter (fun p : Fin 2 × Fin k => ∃ u₁ : Fin 2,
          (∏ t : Fin 2, unit2 (![p.1, u₁] t)) = 1 ∧ ∀ j, stepWeight (unit2 ∘ ![p.1, u₁]) ![i₀, p.2] j = 0)).card : ℚ) /
        (2 * (k : ℚ)) = 1 / (2 * (k : ℚ)) ∧
      ((Finset.univ.filter (fun p : Fin 4 × Fin k => ∃ u₁ : Fin 4,
          (∏ t : Fin 2, unit4 (![p.1, u₁] t)) = 1 ∧ ∀ j, stepWeight (unit4 ∘ ![p.1, u₁]) ![i₀, p.2] j = 0)).card : ℚ) /
        (4 * (k : ℚ)) = 1 / (4 * (k : ℚ)) ∧
      ((Finset.univ.filter (fun p : Fin 6 × Fin k => ∃ u₁ : Fin 6,
          eisenListProd [eisenUnit p.1, eisenUnit u₁] = (1, 0) ∧
          ∀ j, eisenStepWeight (eisenUnit ∘ ![p.1, u₁]) ![i₀, p.2] j = (0, 0))).card : ℚ) /
        (6 * (k : ℚ)) = 1 / (6 * (k : ℚ)) := by
    intro i₀
    refine ⟨?_, ?_, ?_⟩
    · have hfilt : Finset.univ.filter (fun p : Fin 2 × Fin k => ∃ u₁ : Fin 2,
          (∏ t : Fin 2, unit2 (![p.1, u₁] t)) = 1 ∧ ∀ j, stepWeight (unit2 ∘ ![p.1, u₁]) ![i₀, p.2] j = 0) =
          {((1 : Fin 2), i₀)} := by
        ext ⟨u₀, i₁⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨u₁, h⟩
          have hc := (h2_m2 ![u₀, u₁] ![i₀, i₁]).mp h
          exact ⟨hc.1, hc.2.2.symm⟩
        · rintro ⟨h1, h2⟩
          rw [h1, h2]
          exact ⟨1, (h2_m2 ![1, 1] ![i₀, i₀]).mpr ⟨rfl, rfl, rfl⟩⟩
      rw [hfilt, Finset.card_singleton]; norm_num
    · have hfilt : Finset.univ.filter (fun p : Fin 4 × Fin k => ∃ u₁ : Fin 4,
          (∏ t : Fin 2, unit4 (![p.1, u₁] t)) = 1 ∧ ∀ j, stepWeight (unit4 ∘ ![p.1, u₁]) ![i₀, p.2] j = 0) =
          {((2 : Fin 4), i₀)} := by
        ext ⟨u₀, i₁⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨u₁, h⟩
          have hc := (h2_m4 ![u₀, u₁] ![i₀, i₁]).mp h
          exact ⟨hc.1, hc.2.2.symm⟩
        · rintro ⟨h1, h2⟩
          rw [h1, h2]
          exact ⟨2, (h2_m4 ![2, 2] ![i₀, i₀]).mpr ⟨rfl, rfl, rfl⟩⟩
      rw [hfilt, Finset.card_singleton]; norm_num
    · have hfilt : Finset.univ.filter (fun p : Fin 6 × Fin k => ∃ u₁ : Fin 6,
          eisenListProd [eisenUnit p.1, eisenUnit u₁] = (1, 0) ∧
          ∀ j, eisenStepWeight (eisenUnit ∘ ![p.1, u₁]) ![i₀, p.2] j = (0, 0)) =
          {((3 : Fin 6), i₀)} := by
        ext ⟨u₀, i₁⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨u₁, h⟩
          have hc := (h2_m6 ![u₀, u₁] ![i₀, i₁]).mp (by simpa using h)
          exact ⟨hc.1, hc.2.2.symm⟩
        · rintro ⟨h1, h2⟩
          rw [h1, h2]
          exact ⟨3, by simpa using (h2_m6 ![3, 3] ![i₀, i₀]).mpr ⟨rfl, rfl, rfl⟩⟩
      rw [hfilt, Finset.card_singleton]; norm_num
  -- Parts 5 & 6: All odd L impossible for m = 2 and m = 4
  have hodd_m2 : ∀ {L : ℕ}, Odd L → ∀ (a : Fin L → Fin 2) (idx : Fin L → Fin k),
      ¬((∏ t : Fin L, unit2 (a t)) = 1 ∧ ∀ j, stepWeight (unit2 ∘ a) idx j = 0) := by
    intro L hL a idx ⟨_, hwt⟩
    exact odd_impossible_via_mod2 (Int.castRingHom (ZMod 2)) hL (unit2 ∘ a) idx
      (fun t => by change ((unit2 (a t) : ℤ) : ZMod 2) = 1; generalize a t = x; fin_cases x <;> decide) hwt
  have hodd_m4 : ∀ {L : ℕ}, Odd L → ∀ (a : Fin L → Fin 4) (idx : Fin L → Fin k),
      ¬((∏ t : Fin L, unit4 (a t)) = 1 ∧ ∀ j, stepWeight (unit4 ∘ a) idx j = 0) := by
    intro L hL a idx ⟨_, hwt⟩
    exact odd_impossible_via_mod2 gaussianMod2Hom hL (unit4 ∘ a) idx
      (fun t => by change gaussianMod2Hom (unit4 (a t)) = 1; generalize a t = x; fin_cases x <;> decide) hwt
  -- Part 7: L = 3 for m = 6
  have h3_m6 : ∀ (a : Fin 3 → Fin 6) (idx : Fin 3 → Fin k),
      (eisenListProd [eisenUnit (a 0), eisenUnit (a 1), eisenUnit (a 2)] = (1, 0) ∧
        ∀ j, eisenStepWeight (eisenUnit ∘ a) idx j = (0, 0)) ↔
        (((a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2) ∨ (a 0 = 4 ∧ a 1 = 4 ∧ a 2 = 4)) ∧ idx 0 = idx 1 ∧ idx 1 = idx 2) := by
    intro a idx
    constructor
    · rintro ⟨hprod, hwt⟩
      have hidx : idx 0 = idx 1 ∧ idx 1 = idx 2 := by
        by_cases h01 : idx 0 = idx 1
        · by_cases h12 : idx 1 = idx 2
          · exact ⟨h01, h12⟩
          · exfalso
            have h2 := hwt (idx 2)
            rw [eisenStepWeight_fin3] at h2
            have h02 : idx 0 ≠ idx 2 := h01.symm ▸ h12
            simp only [Function.comp_apply, ↓reduceIte, h02, h12] at h2
            change (0 : ℤ × ℤ) + 0 + eisenUnit (a 2) = (0, 0) at h2
            rw [zero_add, zero_add] at h2
            exact eisenUnit_ne_zero (a 2) h2
        · by_cases h02 : idx 0 = idx 2
          · exfalso
            have h1 := hwt (idx 1)
            rw [eisenStepWeight_fin3] at h1
            have h21 : idx 2 ≠ idx 1 := h02 ▸ h01
            simp only [Function.comp_apply, ↓reduceIte, h01, h21] at h1
            change (0 : ℤ × ℤ) + eisenMul (eisenUnit (a 1)) (eisenUnit (a 2)) + 0 = (0, 0) at h1
            rw [zero_add, add_zero] at h1
            exact eisenMul_unit_ne_zero (a 1) (a 2) h1
          · exfalso
            have h0 := hwt (idx 0)
            rw [eisenStepWeight_fin3] at h0
            have h10 : idx 1 ≠ idx 0 := fun h => h01 h.symm
            have h20 : idx 2 ≠ idx 0 := fun h => h02 h.symm
            simp only [Function.comp_apply, ↓reduceIte, h10, h20] at h0
            change eisenListProd [eisenUnit (a 0), eisenUnit (a 1), eisenUnit (a 2)] + 0 + 0 = (0, 0) at h0
            rw [add_zero, add_zero, hprod] at h0
            exact (by decide : ((1 : ℤ), (0 : ℤ)) ≠ (0, 0)) h0
      have h0 := hwt (idx 0)
      rw [eisenStepWeight_fin3, ← hidx.1, ← hidx.2, ← hidx.1] at h0
      simp only [Function.comp_apply, ↓reduceIte] at h0
      exact ⟨(eisen_len3_class (a 0) (a 1) (a 2)).mp ⟨hprod, h0⟩, hidx⟩
    · rintro ⟨ha, h01, h12⟩
      rcases ha with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · constructor
        · rw [h0, h1, h2]; decide
        · intro j
          rw [eisenStepWeight_fin3, ← h12, ← h01]
          simp only [Function.comp_apply, h0, h1, h2]
          by_cases hj : idx 0 = j <;> simp only [hj, ↓reduceIte] <;> decide
      · constructor
        · rw [h0, h1, h2]; decide
        · intro j
          rw [eisenStepWeight_fin3, ← h12, ← h01]
          simp only [Function.comp_apply, h0, h1, h2]
          by_cases hj : idx 0 = j <;> simp only [hj, ↓reduceIte] <;> decide
  -- Part 8: Fresh-step L = 3 probability for m = 6
  have hprob3 : ∀ i₀ : Fin k,
      ((Finset.univ.filter (fun p : (Fin 6 × Fin k) × (Fin 6 × Fin k) => ∃ u₂ : Fin 6,
          eisenListProd [eisenUnit p.1.1, eisenUnit p.2.1, eisenUnit u₂] = (1, 0) ∧
          ∀ j, eisenStepWeight (eisenUnit ∘ ![p.1.1, p.2.1, u₂]) ![i₀, p.1.2, p.2.2] j = (0, 0))).card : ℚ) /
        ((6 * (k : ℚ)) ^ 2) = 1 / (18 * (k : ℚ) ^ 2) := by
    intro i₀
    have hfilt : Finset.univ.filter (fun p : (Fin 6 × Fin k) × (Fin 6 × Fin k) => ∃ u₂ : Fin 6,
        eisenListProd [eisenUnit p.1.1, eisenUnit p.2.1, eisenUnit u₂] = (1, 0) ∧
        ∀ j, eisenStepWeight (eisenUnit ∘ ![p.1.1, p.2.1, u₂]) ![i₀, p.1.2, p.2.2] j = (0, 0)) =
        {(((2 : Fin 6), i₀), ((2 : Fin 6), i₀)), (((4 : Fin 6), i₀), ((4 : Fin 6), i₀))} := by
      ext ⟨⟨u₀, i₁⟩, ⟨u₁, i₂⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨u₂, h⟩
        have hc := (h3_m6 ![u₀, u₁, u₂] ![i₀, i₁, i₂]).mp (by simpa using h)
        have hi1 : i₁ = i₀ := hc.2.1.symm
        have hi2 : i₂ = i₀ := hc.2.2.symm.trans hi1
        rcases hc.1 with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩
        · left; exact ⟨⟨h0, hi1⟩, ⟨h1, hi2⟩⟩
        · right; exact ⟨⟨h0, hi1⟩, ⟨h1, hi2⟩⟩
      · rintro (⟨⟨hu0, hi1⟩, ⟨hu1, hi2⟩⟩ | ⟨⟨hu0, hi1⟩, ⟨hu1, hi2⟩⟩)
        · rw [hu0, hu1, hi1, hi2]
          exact ⟨2, by simpa using (h3_m6 ![2, 2, 2] ![i₀, i₀, i₀]).mpr ⟨Or.inl ⟨rfl, rfl, rfl⟩, rfl, rfl⟩⟩
        · rw [hu0, hu1, hi1, hi2]
          exact ⟨4, by simpa using (h3_m6 ![4, 4, 4] ![i₀, i₀, i₀]).mpr ⟨Or.inr ⟨rfl, rfl, rfl⟩, rfl, rfl⟩⟩
    have hne : ((((2 : Fin 6), i₀), ((2 : Fin 6), i₀)) : (Fin 6 × Fin k) × (Fin 6 × Fin k)) ≠
        (((4 : Fin 6), i₀), ((4 : Fin 6), i₀)) := by
      intro h
      have h24 : (2 : Fin 6) = 4 := congrArg (fun x => x.1.1) h
      revert h24; decide
    rw [hfilt, Finset.card_pair hne]
    push_cast
    field_simp [hk_ne]
    ring
  -- Combine all parts cleanly (Parts 9 and 10 inline to preserve universe polymorphism on R)
  refine ⟨h2_m2, h2_m4, h2_m6, hprob2, hodd_m2, hodd_m4, h3_m6, hprob3, ?_, ?_⟩
  · intro R _ ω x₀ r₀ hω
    refine ⟨by ring, ?_, ?_, fun x y => ?_⟩
    · linear_combination r₀ * hω
    · linear_combination (ω * (ω - 1) * x₀ + (ω ^ 2 - ω + 1) * r₀) * hω
    · unfold eisenEval eisenMul
      push_cast
      linear_combination -(x.2 : R) * (y.2 : R) * hω
  · intro R _ j₀ j₁ hjne
    let lam4 : Fin 4 → R := ![1, -1, 1, -1]
    let idx4 : Fin 4 → Fin k := ![j₀, j₁, j₀, j₁]
    have hprod4 : (∏ t : Fin 4, lam4 t) = 1 := by
      rw [Fin.prod_univ_four]
      simp [lam4]
    have hwt4 : ∀ j, stepWeight lam4 idx4 j = 0 := by
      intro j
      obtain ⟨hs0, hs1, hs2, hs3⟩ := lam4_suffixProds (R := R)
      unfold stepWeight
      rw [Finset.sum_filter, Fin.sum_univ_four]
      simp only [idx4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
      change (if j₀ = j then suffixProd lam4 0 else 0) +
        (if j₁ = j then suffixProd lam4 1 else 0) +
        (if j₀ = j then suffixProd lam4 2 else 0) +
        (if j₁ = j then suffixProd lam4 3 else 0) = 0
      rw [hs0, hs1, hs2, hs3]
      split_ifs <;> ring
    have heval4 : ∀ (x₀ : R) (Radd : Fin k → R), walkEval Radd lam4 idx4 x₀ = x₀ :=
      (affine_walk_unrolling_and_fruitless_criterion_proof.{_, 0} lam4 idx4).2.1.mpr ⟨hprod4, hwt4⟩
    have hesc : (1 : R) + 1 ≠ 0 → ∃ (x₀ : R) (Radd : Fin k → R),
        walkEval Radd (![1, -1] : Fin 2 → R) ![j₀, j₁] x₀ ≠ x₀ := by
      intro h2ne
      refine ⟨1, fun _ => 0, ?_⟩
      have hun := (affine_walk_unrolling_and_fruitless_criterion_proof.{_, 0}
        (![1, -1] : Fin 2 → R) ![j₀, j₁]).1 (fun _ => 0) 1
      rw [hun]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, Finset.sum_const_zero, add_zero, mul_one, one_mul]
      intro hneg
      have : (1 : R) + 1 = 0 := by linear_combination -hneg
      exact h2ne this
    exact ⟨hprod4, hwt4, heval4, hesc⟩

end RhoAutomorphismExact
