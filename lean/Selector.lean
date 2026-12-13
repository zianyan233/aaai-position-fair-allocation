import Allocation

/-! Normalize rows and pick one representative of each permutation orbit.
    An order is a bijection from agents to positions, not its inverse.
    The choice functions stand for fixed tie-breaking rules. -/

noncomputable section

namespace PositionFair

variable {I G : Type}

/-- All profiles obtained by permuting the input rows. -/
def orbit (w : Profile I G) : Set (Profile I G) :=
  Set.range (fun p : Equiv.Perm I => w ∘ p)

theorem orbit_perm (w : Profile I G) (p : Equiv.Perm I) : orbit (w ∘ p) = orbit w := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.trans p, rfl⟩
  · rintro ⟨q, rfl⟩
    refine ⟨q.trans p.symm, ?_⟩
    funext i
    simp

theorem orbit_nonempty (w : Profile I G) : (orbit w).Nonempty :=
  ⟨w, Equiv.refl I, rfl⟩

def representative (S : Set (Profile I G)) : Profile I G := by
  classical
  exact if h : S.Nonempty then Classical.choose h else fun _ _ => 0

def canon (w : Profile I G) : Profile I G := representative (orbit w)

theorem canon_perm (w : Profile I G) (p : Equiv.Perm I) : canon (w ∘ p) = canon w := by
  unfold canon
  rw [orbit_perm]

theorem placement_exists (w : Profile I G) :
    ∃ p : Equiv.Perm I, ∀ i, canon w (p i) = w i := by
  classical
  have h : canon w ∈ orbit w := by
    rw [canon, representative, dif_pos (orbit_nonempty w)]
    exact Classical.choose_spec (orbit_nonempty w)
  obtain ⟨q, hq⟩ := h
  refine ⟨q.symm, ?_⟩
  intro i
  rw [← hq]
  simp

def place (w : Profile I G) : Equiv.Perm I := Classical.choose (placement_exists w)

theorem place_spec (w : Profile I G) (i : I) : canon w (place w i) = w i :=
  Classical.choose_spec (placement_exists w) i

variable [Fintype G]

def normal (u : G → ℝ) (g : G) : ℝ := u g / (∑ h, u h)

def rows (v : Profile I G) : Profile I G := fun i => normal (v i)

theorem rows_perm (v : Profile I G) (p : Equiv.Perm I) : rows (v ∘ p) = rows v ∘ p := rfl

theorem rows_scale (v : Profile I G) (c : I → ℝ) (hc : ∀ i, 0 < c i) :
    rows (fun i g => c i * v i g) = rows v := by
  funext i g
  simp only [rows, normal]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (hc i).ne']

theorem pay_normal_iff {u : G → ℝ} (hu : ∀ g, 0 ≤ u g) (S T : Finset G) :
    pay (normal u) S ≤ pay (normal u) T ↔ pay u S ≤ pay u T := by
  have h0 : 0 ≤ ∑ g, u g := Finset.sum_nonneg fun g _ => hu g
  rcases h0.eq_or_lt with hzero | hpos
  · have hz : ∀ g, u g = 0 :=
      fun g => (Finset.sum_eq_zero_iff_of_nonneg (fun h _ => hu h)).mp hzero.symm g (Finset.mem_univ _)
    simp [pay, normal, hz]
  · unfold pay normal
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_le_mul_iff_left₀ (inv_pos.mpr hpos)

theorem canon_rows_ok {v : Profile I G} (hv : Admissible v) :
    Admissible (canon (rows v)) := by
  intro k g
  obtain ⟨i, rfl⟩ := (place (rows v)).surjective k
  rw [place_spec]
  exact div_nonneg (hv i g) (Finset.sum_nonneg fun h _ => hv i h)

variable [DecidableEq I]

theorem placed_bundle (p : Equiv.Perm I) (A : Allocation I G) (i : I) :
    bundle (p ∘ A) (p i) = bundle A i := by
  ext g
  simp

theorem unplaced_bundle (p : Equiv.Perm I) (A : Allocation I G) (i : I) :
    bundle (p.symm ∘ A) i = bundle A (p i) := by
  ext g
  simp [Equiv.symm_apply_eq]

/-- The input is just the ordered array. No agent names or ordering map are available. -/
def liftRule (R : Mechanism I G) (v : Profile I G) : Allocation I G :=
  (place (rows v)).symm ∘ R (canon (rows v))

def ScaleInvariant (M : Mechanism I G) : Prop :=
  ∀ v : Profile I G, ∀ c : I → ℝ, (∀ i, 0 < c i) → M (fun i g => c i * v i g) = M v

omit [DecidableEq I] in
theorem lift_scale (R : Mechanism I G) : ScaleInvariant (liftRule R) := by
  intro v c hc
  unfold liftRule
  rw [rows_scale v c hc]

theorem lift_PO {R : Mechanism I G} (hR : ∀ w, Admissible w → PO w (R w))
    {v : Profile I G} (hv : Admissible v) : PO v (liftRule R v) := by
  intro B hb j
  have hp := hR _ (canon_rows_ok hv)
  have better : ∀ k, own (canon (rows v)) (R (canon (rows v))) k ≤
      own (canon (rows v)) (place (rows v) ∘ B) k := by
    intro k
    obtain ⟨i, rfl⟩ := (place (rows v)).surjective k
    rw [own, own, place_spec, placed_bundle]
    apply (pay_normal_iff (hv i) _ _).mpr
    have h := hb i
    rw [own, liftRule, unplaced_bundle, own] at h
    exact h
  have h := hp _ better (place (rows v) j)
  rw [own, own, place_spec, placed_bundle] at h
  rw [own, own, liftRule, unplaced_bundle]
  exact (pay_normal_iff (hv j) _ _).mp h

variable [DecidableEq G]

def PEF1 (M : Mechanism I G) : Prop :=
  ∀ v : Profile I G, Admissible v → ∀ (p q : Equiv.Perm I) (i : I),
    OneGap (v i) (bundle (M (v ∘ p.symm)) (p i)) (bundle (M (v ∘ q.symm)) (q i))

omit [DecidableEq I] in
theorem gap_normal {u : G → ℝ} (hu : ∀ g, 0 ≤ u g) {S T : Finset G}
    (h : OneGap (normal u) S T) : OneGap u S T := by
  intro hne
  obtain ⟨g, hg, hle⟩ := h hne
  exact ⟨g, hg, (pay_normal_iff hu _ _).mp hle⟩

theorem lift_EF1 {R : Mechanism I G} (hR : ∀ w, Admissible w → EF1 w (R w))
    {v : Profile I G} (hv : Admissible v) : EF1 v (liftRule R v) := by
  intro i j
  have h := hR _ (canon_rows_ok hv) (place (rows v) i) (place (rows v) j)
  rw [place_spec] at h
  rw [liftRule, unplaced_bundle, unplaced_bundle]
  exact gap_normal (hv i) h

theorem lift_PEF1 {R : Mechanism I G} (hR : ∀ w, Admissible w → EF1 w (R w)) :
    PEF1 (liftRule R) := by
  intro v hv p q i
  have h := hR _ (canon_rows_ok hv) (place (rows v ∘ p.symm) (p i))
    (place (rows v ∘ q.symm) (q i))
  have he : canon (rows v) (place (rows v ∘ p.symm) (p i)) = normal (v i) := by
    calc
      _ = canon (rows v ∘ p.symm) (place (rows v ∘ p.symm) (p i)) := by rw [canon_perm]
      _ = _ := by rw [place_spec]; simp [rows]
  rw [he] at h
  simp only [liftRule, rows_perm, canon_perm, unplaced_bundle]
  exact gap_normal (hv i) h

variable [Fintype I] [Nonempty I]

def base (w : Profile I G) : Allocation I G :=
  Classical.choose (optimum_exists w (Classical.choose (margin_exists w)))

theorem base_ok (w : Profile I G) (hw : Admissible w) : EF1 w (base w) ∧ PO w (base w) := by
  have hd := Classical.choose_spec (margin_exists w)
  have hA := Classical.choose_spec (optimum_exists w (Classical.choose (margin_exists w)))
  exact ⟨optimal_EF1 hw hd hA, optimal_PO hw hd.1 hA⟩

/-- The second question in section 7, including independent positive rescaling. -/
theorem position_fair_mechanism :
    ∃ M : Mechanism I G, ScaleInvariant M ∧ PEF1 M ∧
      ∀ v, Admissible v → EF1 v (M v) ∧ PO v (M v) := by
  have hE : ∀ w : Profile I G, Admissible w → EF1 w (base w) :=
    fun w hw => (base_ok w hw).1
  have hP : ∀ w : Profile I G, Admissible w → PO w (base w) :=
    fun w hw => (base_ok w hw).2
  exact ⟨liftRule base, lift_scale _, lift_PEF1 hE,
    fun _ hv => ⟨lift_EF1 hE hv, lift_PO hP hv⟩⟩

end PositionFair

