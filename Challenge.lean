/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Exact Non-Asymptotic Quotient Pollard-ρ, Cyclotomic Fruitless-Cycle Obstructions, and Automorphism-GGM Lower Bounds

States ten unconditional finite-group, combinatorial, cyclotomic-algebraic, and real-analytic theorems:
- **Thm 1 (Formalizes GLV / WZ):** Free action of `Λ ≤ (ZMod r)ˣ` on `(ZMod r) \ {0}`, quotient size `1 + (r - 1) / m`, and cyclic existence for `m ∣ (r - 1)`.
- **Thm 2 (Original):** Exact factorial identity and unconditional two-sided finite-`N` exponential survival bounds for `S(N, t)`.
- **Thm 3 (Original):** Unconditional finite-`N` Ramanujan `Q(N)` Gaussian sandwich `√(πN/2) - 1 ≤ Q(N) ≤ √(πN/2) + 1` and quotient collision time bounds.
- **Thm 4 (Original):** Exact counting over `(ZMod r)^4`: `m r (r - 1)^2` useful collisions out of `m r^2 (r - 1)` nonzero quotient collisions (ratio `1 - 1/r`).
- **Thm 5 (Original):** Exact affine walk unrolling over any `CommRing R`, iff universal fruitless-cycle criterion, `(a_L, b_L) = (a_0, b_0)`, and hom descent.
- **Thm 6 (Original):** Universal Cyclotomic Fruitless-Cycle Obstruction Theorem in `ℤ`, `GaussianInt`, and Eisenstein `ℤ[ω]`: `L = 2` uniqueness & prob `1/(mk)`, all-odd impossibility for `m ∈ {2, 4}`, exact two `L = 3` cycles for `m = 6` with prob `1/(18k²)`, canonical closure, and primitive 4-cycle witness.
- **Thm 7 (Original):** Exponential naive-walk survival obstruction `(1 - 1/(mk))^L ≤ exp(-L/(mk))` forcing `k ≥ L / (m log(1/ε))`.
- **Thm 8 (Original):** Sharp doubling-escape theorem (`r > 13` for `m ∈ {2, 6}`, `r > 17` for `m = 4`, sharp `r = 17, m = 4` witness) and positive-twist immunity vs. `√m` slowdown.
- **Thm 9 (Original generalization of Shoup 1997):** Automorphism-GGM lower bound `≤ (m C(q, 2) + q + 1) / r` and `ε = 1/2` floor `q ≥ √((r - 2) / m)`.
- **Thm 10 (Original):** Synthesis across nine deployed curves (`secp256k1`, `Curve25519`, `NIST P-256/384/521`, `BLS12-381`, `BN254`, `Pallas`, `Vesta`), tightness `√(π/2) ∈ (1.25, 1.26)`, and bit-gains.
-/

@[expose] public section

namespace RhoAutomorphismExact

open scoped BigOperators
open Finset

noncomputable def birthdaySurvival (N t : ℕ) : ℝ := ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (N : ℝ))
noncomputable def ramanujanQ (N : ℕ) : ℝ := ∑ k ∈ Finset.range N, birthdaySurvival N (k + 1)

def walkEval {R : Type*} [CommRing R] {k : ℕ} (Radd : Fin k → R) :
    ∀ {L : ℕ}, (Fin L → R) → (Fin L → Fin k) → R → R
  | 0, _, _, x₀ => x₀
  | L + 1, lam, idx, x₀ =>
      lam ⟨L, Nat.lt_succ_self L⟩ *
        (walkEval Radd (fun t : Fin L => lam t.castSucc) (fun t : Fin L => idx t.castSucc) x₀ +
          Radd (idx ⟨L, Nat.lt_succ_self L⟩))

def suffixProd {R : Type*} [CommRing R] {L : ℕ} (lam : Fin L → R) (t : Fin L) : R :=
  ∏ s ∈ Finset.univ.filter (fun s : Fin L => t ≤ s), lam s
def stepWeight {R : Type*} [CommRing R] {L k : ℕ} (lam : Fin L → R) (idx : Fin L → Fin k) (j : Fin k) : R :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin L => idx t = j), suffixProd lam t

def unit2 : Fin 2 → ℤ | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1
def unit4 : Fin 4 → GaussianInt | ⟨0, _⟩ => 1 | ⟨1, _⟩ => ⟨0, 1⟩ | ⟨2, _⟩ => -1 | ⟨3, _⟩ => ⟨0, -1⟩
def eisenMul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eisenUnit : Fin 6 → ℤ × ℤ
  | ⟨0, _⟩ => (1, 0) | ⟨1, _⟩ => (1, 1) | ⟨2, _⟩ => (0, 1)
  | ⟨3, _⟩ => (-1, 0) | ⟨4, _⟩ => (-1, -1) | ⟨5, _⟩ => (0, -1)
def eisenListProd : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (1, 0)
  | x :: xs => eisenMul x (eisenListProd xs)
def eisenSuffixProd {L : ℕ} (lam : Fin L → ℤ × ℤ) (t : Fin L) : ℤ × ℤ :=
  eisenListProd (((List.finRange L).filter (fun s => decide (t ≤ s))).map lam)
def eisenStepWeight {L k : ℕ} (lam : Fin L → ℤ × ℤ) (idx : Fin L → Fin k) (j : Fin k) : ℤ × ℤ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin L => idx t = j), eisenSuffixProd lam t
def eisenEval {R : Type*} [CommRing R] (ω : R) (x : ℤ × ℤ) : R := (x.1 : R) + (x.2 : R) * ω

noncomputable def affPoly {r : ℕ} (a b : ZMod r) : Polynomial (ZMod r) :=
  Polynomial.C a + Polynomial.C b * Polynomial.X

open Classical in
noncomputable def ggmBadSet {r q : ℕ} [NeZero r] (Λ : Subgroup (ZMod r)ˣ) (a b : Fin q → ZMod r) (g : ZMod r) :
    Finset (ZMod r) :=
  Finset.univ.filter (fun d : ZMod r =>
    (∃ (i j : Fin q) (u : Λ), i < j ∧
      affPoly (a i) (b i) ≠ Polynomial.C (u.1 : ZMod r) * affPoly (a j) (b j) ∧
      (affPoly (a i) (b i)).eval d = (u.1 : ZMod r) * (affPoly (a j) (b j)).eval d) ∨
    (∃ i : Fin q, affPoly (a i) (b i) ≠ 0 ∧ (affPoly (a i) (b i)).eval d = 0) ∨
    d = g)

def secp256k1_r : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def curve25519_r : ℕ := 0x1000000000000000000000000000000014DEF9DEA2F79CD65812631A5CF5D3ED
def nistP256_r : ℕ := 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
def nistP384_r : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFC7634D81F4372DDF581A0DB248B0A77AECEC196ACCC52973
def nistP521_r : ℕ := 0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409
def bls12_381_r : ℕ := 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
def bn254_r : ℕ := 0x30644E72E131A029B85045B68181585D2833E84879B9709143E1F593F0000001
def pallas_r : ℕ := 0x40000000000000000000000000000000224698FC0994A8DD8C46EB2100000001
def vesta_r : ℕ := 0x40000000000000000000000000000000224698FC094CF91B992D30ED00000001
def deployedCurves : List (ℕ × ℕ × ℕ) :=
  [(secp256k1_r, 6, 256), (curve25519_r, 2, 253), (nistP256_r, 2, 256),
   (nistP384_r, 2, 384), (nistP521_r, 2, 521), (bls12_381_r, 6, 255),
   (bn254_r, 6, 254), (pallas_r, 6, 255), (vesta_r, 6, 255)]

/-- **Theorem 1.** Free action on nonzero elements, exact quotient cardinality `1 + (r - 1) / m`, and existence for `m ∣ (r - 1)`. -/
theorem automorphism_quotient_card
    {r : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ) :
    let m := Nat.card Λ
    0 < m ∧ m ∣ (r - 1) ∧
    (∀ u : Λ, (u : (ZMod r)ˣ) • (0 : ZMod r) = 0) ∧
    (∀ (u : Λ) (x : ZMod r), x ≠ 0 → (u : (ZMod r)ˣ) • x = x → u = 1) ∧
    Nat.card (Quotient (MulAction.orbitRel Λ (ZMod r))) = 1 + (r - 1) / m ∧
    m * (Nat.card (Quotient (MulAction.orbitRel Λ (ZMod r))) - 1) = r - 1 ∧
    (∀ m' : ℕ, 0 < m' → m' ∣ (r - 1) → ∃ Λ' : Subgroup (ZMod r)ˣ, Nat.card Λ' = m') := by sorry

/-- **Theorem 2.** Exact factorial formula and unconditional two-sided finite-`N` exponential survival bounds. -/
theorem birthday_survival_exact_and_bounds
    {N t : ℕ} (hN : 1 ≤ N) (ht : t ≤ N) :
    0 < birthdaySurvival N t ∧ birthdaySurvival N t ≤ 1 ∧
    birthdaySurvival N t = (N.factorial : ℝ) / (((N - t).factorial : ℝ) * (N : ℝ) ^ t) ∧
    birthdaySurvival N t ≤ Real.exp (-((t : ℝ) * ((t : ℝ) - 1) / (2 * (N : ℝ)))) ∧
    (t ≤ N / 2 →
      Real.exp (-((t : ℝ) * ((t : ℝ) - 1) / (2 * (N : ℝ))) -
        (t : ℝ) * ((t : ℝ) - 1) * (2 * (t : ℝ) - 1) / (6 * (N : ℝ) ^ 2)) ≤ birthdaySurvival N t) := by sorry

/-- **Theorem 3.** Unconditional finite-`N` Ramanujan `Q(N)` Gaussian sandwich and quotient collision time bounds. -/
theorem ramanujan_Q_finite_bounds
    {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (Real.pi * (N : ℝ) / 2) - 1 ≤ ramanujanQ N ∧
    ramanujanQ N ≤ Real.sqrt (Real.pi * (N : ℝ) / 2) + 1 ∧
    (∀ (r m : ℕ), 1 ≤ r → 1 ≤ m → m ∣ (r - 1) →
      let Nq := 1 + (r - 1) / m
      Real.sqrt (Real.pi * (r : ℝ) / (2 * (m : ℝ))) ≤ 1 + ramanujanQ Nq ∧
      1 + ramanujanQ Nq ≤ Real.sqrt (Real.pi * (r : ℝ) / (2 * (m : ℝ))) + 2 + Real.sqrt (Real.pi / 2)) := by sorry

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
      ∀ d' : ZMod r, a₁ + d' * b₁ = (u.1 : ZMod r) * (a₂ + d' * b₂) ↔ d' = d) := by sorry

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
      (∏ t : Fin L, φ (lam t)) = 1 ∧ ∀ j : Fin k, stepWeight (fun t => φ (lam t)) idx j = 0) := by sorry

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
      ((1 : R) + 1 ≠ 0 → ∃ (x₀ : R) (Radd : Fin k → R), walkEval Radd (![1, -1] : Fin 2 → R) ![j₀, j₁] x₀ ≠ x₀)) := by sorry

/-- **Theorem 7.** Exponential survival obstruction for naive `k`-adding walks without cycle escape. -/
theorem naive_walk_survival_obstruction
    {m k L : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    0 ≤ 1 - 1 / ((m : ℝ) * (k : ℝ)) ∧
    (1 - 1 / ((m : ℝ) * (k : ℝ))) ^ L ≤ Real.exp (-((L : ℝ) / ((m : ℝ) * (k : ℝ)))) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ε ≤ (1 - 1 / ((m : ℝ) * (k : ℝ))) ^ L →
      (L : ℝ) / ((m : ℝ) * Real.log (1 / ε)) ≤ (k : ℝ)) := by sorry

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
      Real.sqrt (Real.pi * r / 2) < (m : ℝ) * Real.sqrt (Real.pi * r / (2 * (m : ℝ)))) := by sorry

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
      Real.sqrt (((r : ℝ) - 2) / (m : ℝ)) ≤ (q : ℝ)) := by sorry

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
    ((129 / 100 : ℝ) < (1 / 2 : ℝ) * Real.logb 2 6 ∧ (1 / 2 : ℝ) * Real.logb 2 6 < (130 / 100 : ℝ)) := by sorry

end RhoAutomorphismExact
