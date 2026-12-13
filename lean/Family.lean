import Bound
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-! A positive family requiring arbitrarily many removals, with only three agents. -/

noncomputable section
namespace PositionFair.Family

abbrev Agent := Fin 3
abbrev Units (t : ℕ) := Fin t ⊕ Fin (t+1)
abbrev Good (t : ℕ) := Units t ⊕ Bool
abbrev Owners (t : ℕ) := Allocation Agent (Good t)

variable {t : ℕ}

def v (t : ℕ) (i : Agent) : Good t → ℝ
  | .inl _ => if i = 2 then eps t else 1
  | .inr true => if i = 0 then eps t else if i = 1 then 2*(t:ℝ) else 3*(t:ℝ)+1
  | .inr false => if i = 2 then (t:ℝ)+1 else eps t

def A (t : ℕ) : Owners t
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 2

def B (t : ℕ) : Owners t
  | .inl _ => 0
  | .inr true => 1
  | .inr false => 2

theorem card_goods (t : ℕ) : Fintype.card (Good t) = 2*t+3 := by
  simp only [Good, Units, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

theorem positive (ht : 0 < t) (i : Agent) (g : Good t) : 0 < v t i g := by
  have he := (eps_bounds t).1
  cases g with
  | inl u => simp only [v]; split <;> positivity
  | inr b => cases b <;> simp only [v] <;> split_ifs <;> positivity

def count (D : Owners t) (i : Agent) : ℕ :=
  ∑ g : Units t, if D (.inl g) = i then 1 else 0

theorem tally (D : Owners t) :
    count D 0 + count D 1 + count D 2 = 2*t + 1 := by
  unfold count
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _g : Units t, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro g _
      generalize D (.inl g) = i
      fin_cases i <;> decide
    _ = _ := by simp [Units]; omega

def X (t a : ℕ) (i j : Agent) : ℝ :=
  (a : ℝ) + ((if i = 0 then eps t else 0) + (if j = 0 then eps t else 0))

def Y (t b : ℕ) (i j : Agent) : ℝ :=
  (nomY t b i : ℝ) + (if j = 1 then eps t else 0)

def Z (t r : ℕ) (i j : Agent) : ℝ :=
  (nomZ t i j : ℝ) + (r : ℝ)*eps t

theorem ownX (D : Owners t) :
    own (v t) D 0 = X t (count D 0) (D (.inr true)) (D (.inr false)) := by
  simp [own, pay, bundle, Finset.sum_filter, Fintype.sum_sum_type, v, X, count]

theorem ownY (D : Owners t) :
    own (v t) D 1 = Y t (count D 1) (D (.inr true)) (D (.inr false)) := by
  simp [own, pay, bundle, Finset.sum_filter, Fintype.sum_sum_type, v, Y, nomY, count,
    apply_ite Nat.cast, add_assoc]

theorem ownZ (D : Owners t) :
    own (v t) D 2 = Z t (count D 2) (D (.inr true)) (D (.inr false)) := by
  simp [own, pay, bundle, Finset.sum_filter, Fintype.sum_sum_type, v, Z, nomZ, count,
    apply_ite Nat.cast, Finset.sum_mul, ite_mul, add_mul, -Finset.sum_boole]
  ring

theorem product_form (D : Owners t) :
    score (v t) 0 D = own (v t) D 0 * own (v t) D 1 * own (v t) D 2 := by
  simp [score, Fin.prod_univ_succ, mul_assoc]

theorem cap_bound {a b r : ℕ} (ht : 0 < t) (hs : a + b + r = 2*t+1) (i j : Agent) :
    X t a i j * Y t b i j * Z t r i j ≤ (cap t : ℝ) := by
  obtain ⟨hle, heq⟩ := nominal ht hs i j
  rcases hle.eq_or_lt with h | h
  · obtain ⟨hr,hi,hj⟩ := heq h
    subst r
    subst j
    simp only [X,Y,Z,hi, if_false, show (2 : Agent) ≠ 0 by decide,
      show (2 : Agent) ≠ 1 by decide, Nat.cast_zero, zero_mul, add_zero]
    exact le_of_eq (by exact_mod_cast h)
  · have he := (eps_bounds t).1
    have hδ : 2 * eps t ≤ 3 * ((t : ℝ) + 1) * eps t :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) t]) he.le
    apply le_of_lt
    refine small_shift h (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · unfold nomY; split_ifs <;> omega
    · unfold nomZ; split_ifs <;> omega
    · unfold Y; split_ifs <;> positivity
    · unfold Z; positivity
    · unfold X; split_ifs <;> linarith only [hδ, he]
    · unfold Y; split_ifs <;> linarith only [hδ, he]
    · unfold Z
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show r ≤ 3*(t+1) by omega)) he.le

theorem upper (ht : 0 < t) (D : Owners t) : score (v t) 0 D ≤ cap t := by
  rw [product_form, ownX, ownY, ownZ]
  exact cap_bound ht (tally D) _ _

theorem score_A (t : ℕ) : score (v t) 0 (A t) = cap t := by
  rw [product_form, ownX, ownY, ownZ]
  simp [A, X,Y,Z, nomY, nomZ, count, Units, cap]
  ring_nf
  simp

theorem score_B (t : ℕ) : score (v t) 0 (B t) = cap t := by
  rw [product_form, ownX, ownY, ownZ]
  simp [B, X,Y,Z, nomY, nomZ, count, Units, cap]
  ring

theorem removal_gap {S : Finset (Good t)} (hs : S ⊆ bundle (B t) 0) (hc : S.card ≤ t) :
    own (v t) (A t) 0 < pay (v t 0) (bundle (B t) 0 \ S) := by
  have hu : ∀ g : Good t, v t 0 g ≤ 1 := by
    intro g
    cases g with
    | inl a => simp [v]
    | inr b => cases b <;> simpa [v] using (eps_bounds t).2
  have hsum : pay (v t 0) S ≤ (t : ℝ) := by
    calc
      _ ≤ ∑ _g ∈ S, (1:ℝ) := Finset.sum_le_sum (fun g _ => hu g)
      _ = (S.card:ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hc
  have hA : own (v t) (A t) 0 = (t:ℝ) := by
    rw [ownX]; simp [A, X, count, Units]
  have hB : own (v t) (B t) 0 = 2*(t:ℝ)+1 := by
    rw [ownX]; simp [B, X, count, Units]; ring
  have hsplit : pay (v t 0) (bundle (B t) 0 \ S) + pay (v t 0) S = own (v t) (B t) 0 :=
    Finset.sum_sdiff hs
  linarith only [hA,hB,hsum,hsplit]

/-- For each positive deletion budget, three agents suffice to violate it.
    The budget counts goods removed from the better of the two bundles. -/
theorem no_fixed_bound (t : ℕ) (ht : 0 < t) :
    ∃ (w : Profile (Fin 3) (Good t)) (C D : Allocation (Fin 3) (Good t)),
      (∀ i g, 0 < w i g) ∧ 0 < score w 0 C ∧ Optimal w 0 C ∧ Optimal w 0 D ∧
      ∀ S : Finset (Good t), S ⊆ bundle D 0 → S.card ≤ t →
      own w C 0 < pay (w 0) (bundle D 0 \ S) := by
  refine ⟨v t, A t, B t, positive ht, ?_, ?_, ?_, fun _ hs hc => removal_gap hs hc⟩
  · rw [score_A]; unfold cap; positivity
  · exact fun D => (upper ht D).trans_eq (score_A _).symm
  · exact fun D => (upper ht D).trans_eq (score_B _).symm


/-- Rationality of every entry is explicit, not a limiting argument. -/
theorem rational_entry (i : Agent) (g : Good t) :
    ∃ q : ℚ, v t i g = (q : ℝ) := by
  let e : ℚ := 1 / (1024 * ((t : ℚ)+1)^3)
  have he : eps t = (e:ℝ) := by simp [eps, e]
  cases g with
  | inl u =>
    refine ⟨if i = 2 then e else 1, ?_⟩
    simp [v, he, apply_ite (fun q : ℚ => (q : ℝ))]
  | inr b =>
    cases b
    · refine ⟨if i = 2 then (t:ℚ)+1 else e, ?_⟩
      simp [v, he, apply_ite (fun q : ℚ => (q : ℝ))]
    · refine ⟨if i = 0 then e else if i = 1 then 2*(t:ℚ) else 3*(t:ℚ)+1, ?_⟩
      simp [v, he, apply_ite (fun q : ℚ => (q : ℝ))]

/-- Deleting the second block of ordinary goods attains equality. -/
theorem exact_removal (t : ℕ) :
    ∃ S : Finset (Good t), S ⊆ bundle (B t) 0 ∧ S.card = t+1 ∧
      own (v t) (A t) 0 = pay (v t 0) (bundle (B t) 0 \ S) := by
  have h : bundle (A t) 0 ⊆ bundle (B t) 0 := by
    intro g
    rcases g with (g|b)
    · simp [B]
    · cases b <;> simp [A]
  refine ⟨bundle (B t) 0 \ bundle (A t) 0, Finset.sdiff_subset, ?_, ?_⟩
  · have ha : (bundle (A t) 0).card = t := by
      rw [Finset.card_eq_sum_ones, bundle, Finset.sum_filter]
      simp [Fintype.sum_sum_type, A, Units]
    have hb : (bundle (B t) 0).card = 2*t+1 := by
      rw [Finset.card_eq_sum_ones, bundle, Finset.sum_filter]
      simp [Fintype.sum_sum_type, B, Units]
      omega
    rw [Finset.card_sdiff_of_subset h, ha,hb]
    omega
  · rw [Finset.sdiff_sdiff_eq_self h]; rfl

end PositionFair.Family

