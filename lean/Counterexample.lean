import Selector
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! A strictly positive instance. The finite arithmetic certificate enumerates
    five owner positions. The bridge lemmas relate it to the general definitions. -/

namespace PositionFair
namespace Example

abbrev Agent := Fin 3
abbrev Good := Fin 5
abbrev Owners := Allocation Agent Good

def weight (i : Agent) (g : Good) : ℕ :=
  if i = 0 then (if g.val < 3 then 2 else 1)
  else if i = 1 then (if g = 0 ∨ g = 4 then 1 else if g = 3 then 4 else 2)
  else (if g = 3 then 4 else if g = 4 then 2 else 1)

noncomputable def v : Profile Agent Good := fun i g => (weight i g : ℝ)

def A (g : Good) : Agent := if g = 0 then 0 else if g.val < 3 then 1 else 2
def B (g : Good) : Agent := if g.val < 3 then 0 else if g = 3 then 1 else 2

def u (i a b c d e : Agent) : ℕ :=
  (if a = i then weight i 0 else 0) + ((if b = i then weight i 1 else 0) +
  ((if c = i then weight i 2 else 0) + ((if d = i then weight i 3 else 0) +
    (if e = i then weight i 4 else 0))))

def p (a b c d e : Agent) : ℕ :=
  u 0 a b c d e * (u 1 a b c d e * u 2 a b c d e)

theorem exhaustive : ∀ a b c d e : Agent, p a b c d e ≤ 48 := by decide +kernel

theorem positive (i : Agent) (g : Good) : 0 < v i g := by
  have h : ∀ i g, 0 < weight i g := by decide
  exact Nat.cast_pos.mpr (h i g)

theorem as_sum (D : Owners) (i : Agent) :
    own v D i = (u i (D 0) (D 1) (D 2) (D 3) (D 4) : ℝ) := by
  simp [own, pay, bundle, Finset.sum_filter, Fin.sum_univ_succ, v, u, apply_ite Nat.cast]

theorem as_product (D : Owners) :
    score v 0 D = (p (D 0) (D 1) (D 2) (D 3) (D 4) : ℝ) := by
  simp [score, Fin.prod_univ_succ, as_sum, p]

theorem upper (D : Owners) : score v 0 D ≤ 48 := by
  rw [as_product]
  exact_mod_cast exhaustive (D 0) (D 1) (D 2) (D 3) (D 4)

theorem score_A : score v 0 A = 48 := by
  have h : p (A 0) (A 1) (A 2) (A 3) (A 4) = 48 := by decide
  rw [as_product, h]
  norm_num

theorem score_B : score v 0 B = 48 := by
  have h : p (B 0) (B 1) (B 2) (B 3) (B 4) = 48 := by decide
  rw [as_product, h]
  norm_num

theorem gap (g : Good) : own v A 0 + v 0 g < own v B 0 := by
  have h : ∀ g, u 0 (A 0) (A 1) (A 2) (A 3) (A 4) + weight 0 g <
      u 0 (B 0) (B 1) (B 2) (B 3) (B 4) := by decide
  rw [as_sum, as_sum, v]
  exact_mod_cast h g

theorem not_one_gap : ¬ OneGap (v 0) (bundle A 0) (bundle B 0) := by
  intro h
  have hn : (bundle B 0).Nonempty := ⟨0, mem_bundle.mpr (by decide)⟩
  obtain ⟨g, hg, hg'⟩ := h hn
  have hs : pay (v 0) ((bundle B 0).erase g) + v 0 g = pay (v 0) (bundle B 0) :=
    Finset.sum_erase_add _ _ hg
  have hd := gap g
  unfold own at hd
  linarith only [hd, hs, hg']

/-- Section 7's proposed bound fails for two ordinary Nash maximizers.
    In fact even the largest good in the entire instance for agent zero is too small. -/
theorem mnw_counterexample :
    ∃ (w : Profile (Fin 3) (Fin 5)) (X Y : Allocation (Fin 3) (Fin 5)),
      (∀ i g, 0 < w i g) ∧ 0 < score w 0 X ∧
      Optimal w 0 X ∧ Optimal w 0 Y ∧
      (∀ g, own w X 0 + w 0 g < own w Y 0) ∧
      ¬ OneGap (w 0) (bundle X 0) (bundle Y 0) := by
  refine ⟨v, A, B, positive, ?_, ?_, ?_, gap, not_one_gap⟩
  · rw [score_A]; norm_num
  · exact fun D => (upper D).trans_eq score_A.symm
  · exact fun D => (upper D).trans_eq score_B.symm

/-- Relabeling both positions and owners preserves the Nash product. -/
theorem relabel (w : Profile Agent Good) (p₀ : Equiv.Perm Agent) (D : Owners) :
    score (w ∘ p₀.symm) 0 (p₀ ∘ D) = score w 0 D := by
  unfold score
  rw [← Equiv.prod_comp p₀ (fun i => own (w ∘ p₀.symm) (p₀ ∘ D) i + 0)]
  apply Finset.prod_congr rfl
  intro i _
  rw [own, own, placed_bundle]
  simp

/-- A single ordered-profile rule can realize both optima. -/
theorem bad_mnw_rule :
    ∃ M : Mechanism Agent Good, (∀ w, Optimal w 0 (M w)) ∧ ¬ PEF1 M := by
  classical
  let q := Equiv.swap (0 : Agent) 1
  have hq : (v ∘ q.symm) ≠ v := by
    intro hh
    have he := congrFun (congrFun hh 0) 3
    have hq0 : q.symm 0 = 1 := by simp [q]
    simp only [Function.comp_apply, hq0, v] at he
    have hneq : weight 1 3 ≠ weight 0 3 := by decide
    exact hneq (Nat.cast_injective (R := ℝ) he)
  let M : Mechanism Agent Good := fun w =>
    if w = v then A else if w = v ∘ q.symm then q ∘ B else
      Classical.choose (optimum_exists w 0)
  refine ⟨M, ?_, ?_⟩
  · intro w
    by_cases h : w = v
    · subst w
      simp only [M, if_true]
      exact fun D => (upper D).trans_eq score_A.symm
    · by_cases h' : w = v ∘ q.symm
      · subst w
        simp only [M, if_neg hq, if_true]
        intro D
        have hr : q ∘ (q.symm ∘ D) = D := by funext g; simp
        have hu := relabel v q (q.symm ∘ D)
        rw [hr] at hu
        rw [hu, relabel, score_B]
        exact upper _
      · simp only [M, if_neg h, if_neg h']
        exact Classical.choose_spec (optimum_exists w 0)
  · intro h
    have he := h v (fun i g => (positive i g).le) (Equiv.refl Agent) q 0
    change OneGap (v 0) (bundle (M v) 0) (bundle (M (v ∘ q.symm)) (q 0)) at he
    have hA : M v = A := by simp [M]
    have hB : M (v ∘ q.symm) = q ∘ B := by simp [M, hq]
    rw [hA, hB, placed_bundle] at he
    exact not_one_gap he

end Example
end PositionFair

