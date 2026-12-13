import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Additive goods. Every good has exactly one owner, and bundles can be empty.
    Maximizing a product with a small, strictly positive common offset gives
    an EF1 and Pareto optimal allocation even when the ordinary product vanishes. -/

noncomputable section

namespace PositionFair

abbrev Profile (I G : Type) := I → G → ℝ
abbrev Allocation (I G : Type) := G → I
abbrev Mechanism (I G : Type) := Profile I G → Allocation I G

variable {I G : Type}

def Admissible (v : Profile I G) : Prop := ∀ i g, 0 ≤ v i g

def pay (u : G → ℝ) (s : Finset G) : ℝ := ∑ g ∈ s, u g

theorem pay_nonneg {u : G → ℝ} (hu : ∀ g, 0 ≤ u g) (s : Finset G) :
    0 ≤ pay u s :=
  Finset.sum_nonneg fun g _ => hu g

variable [Fintype G] [DecidableEq I]

def bundle (A : Allocation I G) (i : I) : Finset G :=
  Finset.univ.filter (fun g => A g = i)

@[simp] theorem mem_bundle {A : Allocation I G} {i : I} {g : G} :
    g ∈ bundle A i ↔ A g = i := by simp [bundle]

def own (v : Profile I G) (A : Allocation I G) (i : I) : ℝ :=
  pay (v i) (bundle A i)

def PO (v : Profile I G) (A : Allocation I G) : Prop :=
  ∀ B, (∀ i, own v A i ≤ own v B i) → ∀ j, own v B j ≤ own v A j

variable [DecidableEq G]

def OneGap (u : G → ℝ) (S T : Finset G) : Prop :=
  T.Nonempty → ∃ g ∈ T, pay u (T.erase g) ≤ pay u S

def EF1 (v : Profile I G) (A : Allocation I G) : Prop :=
  ∀ i j, OneGap (v i) (bundle A i) (bundle A j)

/-- A common lower bound on all strictly positive within-row utility gaps. -/
def Margin (v : Profile I G) (d : ℝ) : Prop :=
  0 < d ∧ ∀ i (S T : Finset G), pay (v i) S < pay (v i) T →
    pay (v i) S + d ≤ pay (v i) T

variable [Fintype I]

omit [DecidableEq I] [DecidableEq G] in
theorem margin_exists (v : Profile I G) : ∃ d, Margin v d := by
  classical
  let gaps := Finset.univ.image fun z : I × Finset G × Finset G =>
    pay (v z.1) z.2.2 - pay (v z.1) z.2.1
  let s := insert (1 : ℝ) (gaps.filter (0 < ·))
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨s.min' hs, ?_, ?_⟩
  · have h : s.min' hs ∈ s := s.min'_mem hs
    rcases Finset.mem_insert.mp h with h1 | h1
    · rw [h1]; exact zero_lt_one
    · exact (Finset.mem_filter.mp h1).2
  · intro i S T h
    have hmem : pay (v i) T - pay (v i) S ∈ s := by
      apply Finset.mem_insert_of_mem
      refine Finset.mem_filter.mpr ⟨?_, sub_pos.mpr h⟩
      exact Finset.mem_image.mpr ⟨(i, S, T), Finset.mem_univ _, rfl⟩
    linarith [s.min'_le _ hmem]

def score (v : Profile I G) (d : ℝ) (A : Allocation I G) : ℝ :=
  ∏ i, (own v A i + d)

def Optimal (v : Profile I G) (d : ℝ) (A : Allocation I G) : Prop :=
  ∀ B, score v d B ≤ score v d A

theorem optimum_exists [Nonempty I] (v : Profile I G) (d : ℝ) :
    ∃ A, Optimal v d A := by
  classical
  obtain ⟨A, _, h⟩ := Finset.exists_max_image Finset.univ (score v d) Finset.univ_nonempty
  exact ⟨A, fun B => h B (Finset.mem_univ _)⟩

omit [DecidableEq G] in
theorem optimal_PO {v : Profile I G} {d : ℝ} {A : Allocation I G}
    (hv : Admissible v) (hd : 0 < d) (hA : Optimal v d A) :
    PO v A := by
  intro B hb j
  apply le_of_not_gt
  intro hj
  apply (not_lt_of_ge (hA B))
  exact Finset.prod_lt_prod (fun i _ => add_pos_of_nonneg_of_pos (pay_nonneg (hv i) _) hd)
    (fun i _ => add_le_add_left (hb i) d)
    ⟨j, Finset.mem_univ _, add_lt_add_left hj d⟩

omit [DecidableEq G] in
theorem two_factor (v : Profile I G) (d : ℝ) (A : Allocation I G) {i j : I}
    (hij : i ≠ j) :
    score v d A = (own v A i + d) * (own v A j + d) *
      ∏ k ∈ (Finset.univ.erase i).erase j, (own v A k + d) := by
  have hj : j ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
  rw [mul_assoc, Finset.mul_prod_erase _ (fun k => own v A k + d) hj,
    Finset.mul_prod_erase _ (fun k => own v A k + d) (Finset.mem_univ i)]
  rfl

theorem transfer_bound {v : Profile I G} {d : ℝ} {A : Allocation I G}
    (hv : Admissible v) (hd : 0 < d) (hA : Optimal v d A)
    {i j : I} (hij : i ≠ j) {g : G} (hg : g ∈ bundle A j) :
    v i g * (own v A j + d) ≤ v j g * (own v A i + d + v i g) := by
  let B := Function.update A g i
  have hg' := mem_bundle.mp hg
  have hi : bundle B i = insert g (bundle A i) := by
    ext h
    by_cases hh : h = g
    · subst h; simp [B]
    · simp [B, hh]
  have hj : bundle B j = (bundle A j).erase g := by
    ext h
    by_cases hh : h = g
    · subst h; simp [B, hij]
    · simp [B, hh]
  let rest := (Finset.univ.erase i).erase j
  have hr : (∏ k ∈ rest, (own v B k + d)) = ∏ k ∈ rest, (own v A k + d) := by
    apply Finset.prod_congr rfl
    intro k hk
    have hkj := (Finset.mem_erase.mp hk).1
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hbk : bundle B k = bundle A k := by
      ext h
      by_cases hh : h = g
      · subst h; simp [B, hg', Ne.symm hki, Ne.symm hkj]
      · simp [B, hh]
    simp only [own, hbk]
  have hrpos : 0 < ∏ k ∈ rest, (own v A k + d) :=
    Finset.prod_pos (fun k _ => add_pos_of_nonneg_of_pos (pay_nonneg (hv k) _) hd)
  have hop := hA B
  rw [two_factor v d B hij, two_factor v d A hij, hr] at hop
  have hpair := (mul_le_mul_iff_left₀ hrpos).mp hop
  have hni : g ∉ bundle A i := by simp [hg', Ne.symm hij]
  have hbi : own v B i = v i g + own v A i := by
    simp only [own, hi, pay, Finset.sum_insert hni]
  have hbj : own v B j + v j g = own v A j := by
    rw [own, hj]
    exact Finset.sum_erase_add _ _ hg
  rw [hbi, show own v B j = own v A j - v j g by linarith] at hpair
  linarith only [hpair]

theorem optimal_EF1 {v : Profile I G} {d : ℝ} {A : Allocation I G}
    (hv : Admissible v) (hd : Margin v d) (hA : Optimal v d A) :
    EF1 v A := by
  intro i j hne
  by_contra h
  have bad : ∀ g ∈ bundle A j, own v A i < pay (v i) ((bundle A j).erase g) :=
    fun g hg => lt_of_not_ge fun he => h ⟨g, hg, he⟩
  obtain ⟨g₀, hg₀⟩ := hne
  have split : ∀ g ∈ bundle A j,
      pay (v i) ((bundle A j).erase g) + v i g = pay (v i) (bundle A j) :=
    fun g hg => Finset.sum_erase_add _ _ hg
  have raised : ∀ g ∈ bundle A j, own v A i + d + v i g ≤ pay (v i) (bundle A j) := by
    intro g hg
    rw [← split g hg]
    exact add_le_add_left (hd.2 i _ _ (bad g hg)) _
  have hij : i ≠ j := by
    intro heq
    subst j
    have hbad := raised g₀ hg₀
    unfold own at hbad
    linarith only [hbad, hd.1, hv i g₀]
  have pos : 0 < pay (v i) (bundle A j) := by
    have hnon : 0 ≤ own v A i := pay_nonneg (hv i) _
    linarith only [raised g₀ hg₀, hnon, hd.1, hv i g₀]
  have hs : pay (v i) (bundle A j) * (own v A j + d) ≤
      own v A j * pay (v i) (bundle A j) := by
    change (∑ g ∈ bundle A j, v i g) * _ ≤ (∑ g ∈ bundle A j, v j g) * _
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum fun g hg => (transfer_bound hv hd.1 hA hij hg).trans
      (mul_le_mul_of_nonneg_left (raised g hg) (hv j g))
  linarith only [hs, mul_pos pos hd.1]

theorem ef1_po_exists [Nonempty I] {v : Profile I G} (hv : Admissible v) :
    ∃ A, EF1 v A ∧ PO v A := by
  obtain ⟨d, hd⟩ := margin_exists v
  obtain ⟨A, hA⟩ := optimum_exists v d
  exact ⟨A, optimal_EF1 hv hd hA, optimal_PO hv hd.1 hA⟩

end PositionFair

