/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import RhoAutomorphismExact.Defs
import RhoAutomorphismExact.Thm1
import RhoAutomorphismExact.Thm2
import RhoAutomorphismExact.Thm3
import RhoAutomorphismExact.Thm4
import RhoAutomorphismExact.Thm5
import RhoAutomorphismExact.Thm6
import RhoAutomorphismExact.Thm7
import RhoAutomorphismExact.Thm8
import RhoAutomorphismExact.Thm9
import RhoAutomorphismExact.Thm10

/-!
# Complete Machine-Checked Proofs for `rho-automorphism-exact-lean`

Exports all ten theorems from `Challenge.lean` with complete proofs containing no placeholders,
relying strictly on standard Lean/Mathlib foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace RhoAutomorphismExact

open scoped BigOperators
open Finset

/-- **Theorem 1.** Free action on nonzero elements, exact quotient cardinality `1 + (r - 1) / m`, and existence for `m ∣ (r - 1)`. -/
theorem automorphism_quotient_card
    {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ) :
    let m := Nat.card Λ
    0 < m ∧ m ∣ (r - 1) ∧
    (∀ u : Λ, (u : (ZMod r)ˣ) • (0 : ZMod r) = 0) ∧
    (∀ (u : Λ) (x : ZMod r), x ≠ 0 → (u : (ZMod r)ˣ) • x = x → u = 1) ∧
    Nat.card (Quotient (MulAction.orbitRel Λ (ZMod r))) = 1 + (r - 1) / m ∧
    m * (Nat.card (Quotient (MulAction.orbitRel Λ (ZMod r))) - 1) = r - 1 ∧
    (∀ m' : ℕ, 0 < m' → m' ∣ (r - 1) → ∃ Λ' : Subgroup (ZMod r)ˣ, Nat.card Λ' = m') :=
  automorphism_quotient_card_proof Λ

/-- **Theorem 2.** Exact factorial formula and unconditional two-sided finite-`N` exponential survival bounds. -/
theorem birthday_survival_exact_and_bounds
    {N t : ℕ} (hN : 1 ≤ N) (ht : t ≤ N) :
    0 < birthdaySurvival N t ∧ birthdaySurvival N t ≤ 1 ∧
    birthdaySurvival N t = (N.factorial : ℝ) / (((N - t).factorial : ℝ) * (N : ℝ) ^ t) ∧
    birthdaySurvival N t ≤ Real.exp (-((t : ℝ) * ((t : ℝ) - 1) / (2 * (N : ℝ)))) ∧
    (t ≤ N / 2 →
      Real.exp (-((t : ℝ) * ((t : ℝ) - 1) / (2 * (N : ℝ))) -
        (t : ℝ) * ((t : ℝ) - 1) * (2 * (t : ℝ) - 1) / (6 * (N : ℝ) ^ 2)) ≤ birthdaySurvival N t) :=
  birthday_survival_exact_and_bounds_proof hN ht

/-- **Theorem 3.** Unconditional finite-`N` Ramanujan `Q(N)` Gaussian sandwich and quotient collision time bounds. -/
theorem ramanujan_Q_finite_bounds
    {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (Real.pi * (N : ℝ) / 2) - 1 ≤ ramanujanQ N ∧
    ramanujanQ N ≤ Real.sqrt (Real.pi * (N : ℝ) / 2) + 1 ∧
    (∀ (r m : ℕ), 1 ≤ r → 1 ≤ m → m ∣ (r - 1) →
      let Nq := 1 + (r - 1) / m
      Real.sqrt (Real.pi * (r : ℝ) / (2 * (m : ℝ))) ≤ 1 + ramanujanQ Nq ∧
      1 + ramanujanQ Nq ≤ Real.sqrt (Real.pi * (r : ℝ) / (2 * (m : ℝ))) + 2 + Real.sqrt (Real.pi / 2)) :=
  ramanujan_Q_finite_bounds_proof hN

open Classical in
/-- **Theorem 4.** Exact finite linear-algebra counting of useful vs. degenerate nonzero quotient collisions. -/
theorem useful_quotient_collision_exact_prob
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
      ∀ d' : ZMod r, a₁ + d' * b₁ = (u.1 : ZMod r) * (a₂ + d' * b₂) ↔ d' = d) :=
  useful_quotient_collision_exact_prob_proof Λ d

/-- **Theorem 5.** Exact affine walk unrolling, iff universal fruitless-cycle criterion, and ring-homomorphism descent. -/
theorem affine_walk_unrolling_and_fruitless_criterion
    {R : Type*} [CommRing R] {L k : ℕ} (lam : Fin L → R) (idx : Fin L → Fin k) :
    (∀ (Radd : Fin k → R) (x₀ : R),
      walkEval Radd lam idx x₀ = (∏ t : Fin L, lam t) * x₀ + ∑ j : Fin k, stepWeight lam idx j * Radd j) ∧
    ((∀ (x₀ : R) (Radd : Fin k → R), walkEval Radd lam idx x₀ = x₀) ↔
      ((∏ t : Fin L, lam t) = 1 ∧ ∀ j : Fin k, stepWeight lam idx j = 0)) ∧
    (((∏ t : Fin L, lam t) = 1 ∧ ∀ j : Fin k, stepWeight lam idx j = 0) →
      ∀ (a₀ b₀ : R) (c e : Fin k → R), walkEval c lam idx a₀ = a₀ ∧ walkEval e lam idx b₀ = b₀) ∧
    (∀ {S : Type*} [CommRing S] (φ : R →+* S),
      ((∏ t : Fin L, lam t) = 1 ∧ ∀ j : Fin k, stepWeight lam idx j = 0) →
      (∏ t : Fin L, φ (lam t)) = 1 ∧ ∀ j : Fin k, stepWeight (fun t => φ (lam t)) idx j = 0) :=
  affine_walk_unrolling_and_fruitless_criterion_proof lam idx

open Classical in
/-- **Theorem 6.** Universal Cyclotomic Fruitless-Cycle Obstruction Theorem (`m ∈ {2, 4, 6}`), canonical-closure probabilities, and primitive 4-cycle witness. -/
theorem fruitless_short_cycle_classification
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
      ((1 : R) + 1 ≠ 0 → ∃ (x₀ : R) (Radd : Fin k → R), walkEval Radd (![1, -1] : Fin 2 → R) ![j₀, j₁] x₀ ≠ x₀)) :=
  fruitless_short_cycle_classification_proof hk

/-- **Theorem 7.** Exponential survival obstruction for naive `k`-adding walks without cycle escape. -/
theorem naive_walk_survival_obstruction
    {m k L : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    0 ≤ 1 - 1 / ((m : ℝ) * (k : ℝ)) ∧
    (1 - 1 / ((m : ℝ) * (k : ℝ))) ^ L ≤ Real.exp (-((L : ℝ) / ((m : ℝ) * (k : ℝ)))) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ε ≤ (1 - 1 / ((m : ℝ) * (k : ℝ))) ^ L →
      (L : ℝ) / ((m : ℝ) * Real.log (1 / ε)) ≤ (k : ℝ)) :=
  naive_walk_survival_obstruction_proof hm hk

/-- **Theorem 8.** Sharp doubling-escape theorem (`r > 13` for `m ∈ {2, 6}`, `r > 17` for `m = 4`, sharp witness at `r = 17, m = 4`) and positive-twist immunity vs. `√m` cost tradeoff. -/
theorem cycle_escape_and_positive_twist_tradeoff :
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
      Real.sqrt (Real.pi * r / 2) < (m : ℝ) * Real.sqrt (Real.pi * r / (2 * (m : ℝ)))) :=
  cycle_escape_and_positive_twist_tradeoff_proof

open Classical in
/-- **Theorem 9.** Automorphism-enhanced Shoup Generic Group Model lower bound over prime `ZMod r`. -/
theorem automorphism_ggm_shoup_lower_bound
    {r q : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (a b : Fin q → ZMod r) (g : ZMod r) :
    let m := Nat.card Λ
    (ggmBadSet Λ a b g).card ≤ m * q.choose 2 + q + 1 ∧
    ((ggmBadSet Λ a b g).card : ℝ) / (r : ℝ) ≤ ((m * q.choose 2 + q + 1 : ℕ) : ℝ) / (r : ℝ) ∧
    (2 ≤ m → ∀ ε : ℝ, 0 < ε → ε ≤ ((m * q.choose 2 + q + 1 : ℕ) : ℝ) / (r : ℝ) →
      Real.sqrt ((2 * ε * (r : ℝ) - 2) / (m : ℝ)) ≤ (q : ℝ)) ∧
    (2 ≤ m → (1 / 2 : ℝ) ≤ ((m * q.choose 2 + q + 1 : ℕ) : ℝ) / (r : ℝ) →
      Real.sqrt (((r : ℝ) - 2) / (m : ℝ)) ≤ (q : ℝ)) :=
  automorphism_ggm_shoup_lower_bound_proof Λ a b g

open Classical in
/-- **Theorem 10.** Concrete synthesis across all nine deployed curves, matching tightness ratio `√(π/2) ∈ (1.25, 1.26)`, and exact automorphism bit-gains. -/
theorem deployed_curves_tight_security_envelope :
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
    ((129 / 100 : ℝ) < (1 / 2 : ℝ) * Real.logb 2 6 ∧ (1 / 2 : ℝ) * Real.logb 2 6 < (130 / 100 : ℝ)) :=
  deployed_curves_tight_security_envelope_proof

end RhoAutomorphismExact
