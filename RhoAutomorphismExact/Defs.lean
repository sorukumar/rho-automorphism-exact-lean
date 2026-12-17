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
# Core Definitions (shared with `Challenge.lean`)

Exact mirror of all definitions used in the ten theorem statements of `Challenge.lean`.
Every definition here is identical up to whitespace to the copy inside `Challenge.lean`, so the two
modules elaborate the theorem signatures to definitionally identical terms.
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

end RhoAutomorphismExact
