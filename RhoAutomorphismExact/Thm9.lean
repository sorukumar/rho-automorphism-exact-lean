/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import RhoAutomorphismExact.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic

/-!
# Theorem 9: Automorphism-Enhanced Shoup Generic Group Model Lower Bound

Over prime `ZMod r` with order-`m` automorphism subgroup `Λ ≤ (ZMod r)ˣ`, proves via
`Polynomial.card_roots'` that the set of secrets `d` triggering any nontrivial orbit collision,
nontrivial zero hit, or lucky guess `g` has cardinality `≤ m * C(q, 2) + q + 1`, yielding
probability `≤ (m * C(q, 2) + q + 1) / r` and concrete query floor `q ≥ √((r - 2) / m)` at
`ε = 1 / 2` for `m ≥ 2`.
-/

public section

namespace RhoAutomorphismExact

open scoped BigOperators
open Finset

private lemma card_fin_lt_pairs (q : ℕ) :
    (Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2)).card = q.choose 2 := by
  induction q with
  | zero => simp
  | succ n ih =>
      have hsplit : Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2) =
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => (p.1.castSucc, p.2.castSucc)) ∪
          (Finset.univ : Finset (Fin n)).image (fun i => (i.castSucc, ⟨n, Nat.lt_succ_self n⟩)) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hij
          by_cases hjn : j.val < n
          · left
            have hin : i.val < n := lt_trans (Fin.lt_def.mp hij) hjn
            refine ⟨(⟨i.val, hin⟩, ⟨j.val, hjn⟩), ?_, ?_⟩
            · exact Fin.lt_def.mpr (Fin.lt_def.mp hij)
            · ext <;> rfl
          · right
            have hjn' : n ≤ j.val := Nat.not_lt.mp hjn
            have hj_lt : j.val < n + 1 := j.isLt
            have hj_eq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show j.val = n by omega)
            have hin : i.val < n := by
              have hij' : i.val < j.val := Fin.lt_def.mp hij
              omega
            refine ⟨⟨i.val, hin⟩, ?_⟩
            ext
            · rfl
            · simp [hj_eq]
        · rintro (⟨⟨i', j'⟩, hlt, heq⟩ | ⟨i', heq⟩)
          · cases heq
            exact Fin.castSucc_lt_castSucc_iff.mpr hlt
          · cases heq
            exact Fin.lt_def.mpr i'.isLt
      have hdisj : Disjoint
          ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => (p.1.castSucc, p.2.castSucc)))
          ((Finset.univ : Finset (Fin n)).image (fun i => (i.castSucc, ⟨n, Nat.lt_succ_self n⟩))) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_image] at hp1 hp2
        rcases hp1 with ⟨⟨_, j'⟩, _, rfl⟩
        rcases hp2 with ⟨_, _, h⟩
        have hv : j'.val = n := by
          have := congrArg (fun x : Fin (n + 1) × Fin (n + 1) => x.2.val) h
          simpa using this.symm
        omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      have hinj1 : Function.Injective (fun p : Fin n × Fin n => (p.1.castSucc, p.2.castSucc)) := by
        intro p₁ p₂ h
        ext
        · exact congrArg (fun x : Fin (n + 1) × Fin (n + 1) => x.1.val) h
        · exact congrArg (fun x : Fin (n + 1) × Fin (n + 1) => x.2.val) h
      have hinj2 : Function.Injective (fun i : Fin n => (i.castSucc, (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)))) := by
        intro i₁ i₂ h
        exact Fin.ext (congrArg (fun x : Fin (n + 1) × Fin (n + 1) => x.1.val) h)
      rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2, ih]
      simp [Nat.choose_succ_succ, add_comm]

private lemma affPoly_natDegree_le_one {r : ℕ} (a b : ZMod r) :
    (affPoly a b).natDegree ≤ 1 := by
  unfold affPoly
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · simp
  · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    exact Polynomial.natDegree_X_le

private lemma card_eval_zero_le_one {r : ℕ} [Fact (Nat.Prime r)]
    (p : Polynomial (ZMod r)) (hp0 : p ≠ 0) (hdeg : p.natDegree ≤ 1) :
    (Finset.univ.filter (fun d : ZMod r => p.eval d = 0)).card ≤ 1 := by
  have hsub : Finset.univ.filter (fun d : ZMod r => p.eval d = 0) ⊆ p.roots.toFinset := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
    exact hd
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' p) hdeg))

open Classical in
theorem automorphism_ggm_shoup_lower_bound_proof
    {r q : ℕ} [Fact (Nat.Prime r)] (Λ : Subgroup (ZMod r)ˣ)
    (a b : Fin q → ZMod r) (g : ZMod r) :
    let m := Nat.card Λ
    (ggmBadSet Λ a b g).card ≤ m * q.choose 2 + q + 1 ∧
    ((ggmBadSet Λ a b g).card : ℝ) / (r : ℝ) ≤ ((m * q.choose 2 + q + 1 : ℕ) : ℝ) / (r : ℝ) ∧
    (2 ≤ m → ∀ ε : ℝ, 0 < ε → ε ≤ ((m * q.choose 2 + q + 1 : ℕ) : ℝ) / (r : ℝ) →
      Real.sqrt ((2 * ε * (r : ℝ) - 2) / (m : ℝ)) ≤ (q : ℝ)) ∧
    (2 ≤ m → (1 / 2 : ℝ) ≤ ((m * q.choose 2 + q + 1 : ℕ) : ℝ) / (r : ℝ) →
      Real.sqrt (((r : ℝ) - 2) / (m : ℝ)) ≤ (q : ℝ)) := by
  have hr_prime : Nat.Prime r := Fact.out
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_prime.pos
  have hcard_Λ : Fintype.card Λ = Nat.card Λ := (Nat.card_eq_fintype_card (α := Λ)).symm
  let pairs := Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2)
  let S₁ : Finset (ZMod r) :=
    (pairs ×ˢ (Finset.univ : Finset Λ)).biUnion (fun x =>
      let p := affPoly (a x.1.1) (b x.1.1) - Polynomial.C (x.2.1 : ZMod r) * affPoly (a x.1.2) (b x.1.2)
      if p ≠ 0 then Finset.univ.filter (fun d : ZMod r => p.eval d = 0) else ∅)
  let S₂ : Finset (ZMod r) :=
    (Finset.univ : Finset (Fin q)).biUnion (fun i =>
      if affPoly (a i) (b i) ≠ 0 then Finset.univ.filter (fun d : ZMod r => (affPoly (a i) (b i)).eval d = 0) else ∅)
  let S₃ : Finset (ZMod r) := {g}
  have hsub : ggmBadSet Λ a b g ⊆ S₁ ∪ S₂ ∪ S₃ := by
    intro d hd
    simp only [ggmBadSet, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    simp only [Finset.mem_union]
    rcases hd with ⟨i, j, u, hij, hne, heval⟩ | ⟨i, hne, heval⟩ | hdg
    · left; left
      simp only [S₁, Finset.mem_biUnion, Finset.mem_product, pairs, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨((i, j), u), ⟨hij, trivial⟩, ?_⟩
      have hpne : affPoly (a i) (b i) - Polynomial.C (u.1 : ZMod r) * affPoly (a j) (b j) ≠ 0 :=
        sub_ne_zero.mpr hne
      dsimp only
      split_ifs with hcond
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        exact sub_eq_zero.mpr heval
      · exact absurd hpne hcond
    · left; right
      simp only [S₂, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, by simp [hne, heval]⟩
    · right
      simp [S₃, hdg]
  have hS1_card : S₁.card ≤ Nat.card Λ * q.choose 2 := by
    have hbi := Finset.card_biUnion_le (s := pairs ×ˢ (Finset.univ : Finset Λ))
      (t := fun x =>
        let p := affPoly (a x.1.1) (b x.1.1) - Polynomial.C (x.2.1 : ZMod r) * affPoly (a x.1.2) (b x.1.2)
        if p ≠ 0 then Finset.univ.filter (fun d : ZMod r => p.eval d = 0) else ∅)
    have hle1 : ∀ x ∈ pairs ×ˢ (Finset.univ : Finset Λ),
        (if affPoly (a x.1.1) (b x.1.1) - Polynomial.C (x.2.1 : ZMod r) * affPoly (a x.1.2) (b x.1.2) ≠ 0
          then Finset.univ.filter (fun d : ZMod r =>
            (affPoly (a x.1.1) (b x.1.1) - Polynomial.C (x.2.1 : ZMod r) * affPoly (a x.1.2) (b x.1.2)).eval d = 0)
          else ∅).card ≤ 1 := by
      intro x _
      split_ifs with hp0
      · have hdeg : (affPoly (a x.1.1) (b x.1.1) -
            Polynomial.C (x.2.1 : ZMod r) * affPoly (a x.1.2) (b x.1.2)).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (affPoly_natDegree_le_one _ _) ?_)
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (affPoly_natDegree_le_one _ _)
        exact card_eval_zero_le_one _ hp0 hdeg
      · simp
    have hsum_le : (∑ x ∈ pairs ×ˢ (Finset.univ : Finset Λ),
        (if affPoly (a x.1.1) (b x.1.1) - Polynomial.C (x.2.1 : ZMod r) * affPoly (a x.1.2) (b x.1.2) ≠ 0
          then Finset.univ.filter (fun d : ZMod r =>
            (affPoly (a x.1.1) (b x.1.1) - Polynomial.C (x.2.1 : ZMod r) * affPoly (a x.1.2) (b x.1.2)).eval d = 0)
          else ∅).card) ≤ (pairs ×ˢ (Finset.univ : Finset Λ)).card := by
      simpa using Finset.sum_le_sum hle1
    have hprod_card : (pairs ×ˢ (Finset.univ : Finset Λ)).card = Nat.card Λ * q.choose 2 := by
      rw [Finset.card_product, Finset.card_univ, hcard_Λ, card_fin_lt_pairs, mul_comm]
    exact le_trans hbi (hprod_card ▸ hsum_le)
  have hS2_card : S₂.card ≤ q := by
    have hbi := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin q)))
      (t := fun i =>
        if affPoly (a i) (b i) ≠ 0 then Finset.univ.filter (fun d : ZMod r => (affPoly (a i) (b i)).eval d = 0) else ∅)
    have hle1 : ∀ i ∈ (Finset.univ : Finset (Fin q)),
        (if affPoly (a i) (b i) ≠ 0 then
          Finset.univ.filter (fun d : ZMod r => (affPoly (a i) (b i)).eval d = 0) else ∅).card ≤ 1 := by
      intro i _
      split_ifs with hp0
      · exact card_eval_zero_le_one _ hp0 (affPoly_natDegree_le_one _ _)
      · simp
    have hsum_le : (∑ i : Fin q,
        (if affPoly (a i) (b i) ≠ 0 then
          Finset.univ.filter (fun d : ZMod r => (affPoly (a i) (b i)).eval d = 0) else ∅).card) ≤ q := by
      simpa using Finset.sum_le_sum hle1
    exact le_trans hbi hsum_le
  have hcard_le : (ggmBadSet Λ a b g).card ≤ Nat.card Λ * q.choose 2 + q + 1 := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (S₁ ∪ S₂) S₃
    have h3 := Finset.card_union_le S₁ S₂
    have hS3 : S₃.card = 1 := Finset.card_singleton g
    omega
  have hprob_le : ((ggmBadSet Λ a b g).card : ℝ) / (r : ℝ) ≤
      ((Nat.card Λ * q.choose 2 + q + 1 : ℕ) : ℝ) / (r : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (le_of_lt hr_pos)
  have hq_lb : 2 ≤ Nat.card Λ → ∀ ε : ℝ, 0 < ε →
      ε ≤ ((Nat.card Λ * q.choose 2 + q + 1 : ℕ) : ℝ) / (r : ℝ) →
      Real.sqrt ((2 * ε * (r : ℝ) - 2) / (Nat.card Λ : ℝ)) ≤ (q : ℝ) := by
    intro hm2 ε _ hε
    have hm_pos : (0 : ℝ) < (Nat.card Λ : ℝ) := by exact_mod_cast (by omega : 0 < Nat.card Λ)
    have hquad_nat : 2 * (Nat.card Λ * q.choose 2 + q + 1) ≤ Nat.card Λ * q ^ 2 + 2 := by
      have hch : 2 * q.choose 2 = q * (q - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd]
      have hmul : 2 * (Nat.card Λ * q.choose 2) = Nat.card Λ * (q * (q - 1)) := by
        calc 2 * (Nat.card Λ * q.choose 2) = Nat.card Λ * (2 * q.choose 2) := by ring
          _ = Nat.card Λ * (q * (q - 1)) := by rw [hch]
      cases q with
      | zero => simp
      | succ k =>
          have hsub : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
          rw [mul_add, mul_add, hmul, hsub]
          have hsq : (k + 1) ^ 2 = (k + 1) * k + (k + 1) := by ring
          rw [hsq, mul_add]
          have h2k : 2 * (k + 1) ≤ Nat.card Λ * (k + 1) := Nat.mul_le_mul_right (k + 1) hm2
          have hstep : Nat.card Λ * ((k + 1) * k) + 2 * (k + 1) ≤
              Nat.card Λ * ((k + 1) * k) + Nat.card Λ * (k + 1) := Nat.add_le_add_left h2k _
          linarith
    have hquad_real : 2 * ((Nat.card Λ * q.choose 2 + q + 1 : ℕ) : ℝ) ≤ (Nat.card Λ : ℝ) * (q : ℝ) ^ 2 + 2 := by
      exact_mod_cast hquad_nat
    have hεr : ε * (r : ℝ) ≤ ((Nat.card Λ * q.choose 2 + q + 1 : ℕ) : ℝ) := (le_div_iff₀ hr_pos).mp hε
    have hbound : (2 * ε * (r : ℝ) - 2) / (Nat.card Λ : ℝ) ≤ (q : ℝ) ^ 2 := by
      rw [div_le_iff₀ hm_pos]
      linarith
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg q, hbound⟩
  have hq_half : 2 ≤ Nat.card Λ →
      (1 / 2 : ℝ) ≤ ((Nat.card Λ * q.choose 2 + q + 1 : ℕ) : ℝ) / (r : ℝ) →
      Real.sqrt (((r : ℝ) - 2) / (Nat.card Λ : ℝ)) ≤ (q : ℝ) := by
    intro hm2 hhalf
    have h := hq_lb hm2 (1 / 2) (by norm_num) hhalf
    convert h using 2
    ring
  exact ⟨hcard_le, hprob_le, hq_lb, hq_half⟩

end RhoAutomorphismExact
