import Allocation
import Mathlib.Tactic.Zify
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! A finite product bound for the three-agent family.
    The parameter t is one less than the number of removals needed. -/

noncomputable section
namespace PositionFair.Family

def cap (t : ℕ) := t * (t + 1) * (4 * t + 2)

theorem odd_product {x y d : ℕ} (h : x + y ≤ 2 * d + 1) :
    x * y ≤ d * (d + 1) := by
  have h0 : x ≤ d ∨ y ≤ d := by omega
  rcases h0 with hx | hy
  · have hx' := Nat.mul_le_mul_left x h
    zify at hx hx' ⊢
    nlinarith only [hx, hx', sq_nonneg ((x : ℤ) - d)]
  · have hy' := Nat.mul_le_mul_left y h
    zify at hy hy' ⊢
    nlinarith only [hy, hy', sq_nonneg ((y : ℤ) - d)]

theorem even_product {x y d : ℕ} (h : x + y ≤ 2 * d) : x * y ≤ d * d := by
  have h0 := Nat.mul_le_mul h h
  zify at h0 ⊢
  nlinarith only [h0, sq_nonneg ((x : ℤ) - y)]

theorem product_bound {x y z d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (h : x + y ≤ 2 * d + 1) (hz : z ≤ q) :
    x * y * z ≤ d * (d + 1) * q ∧
    (x * y * z = d * (d + 1) * q → x + y = 2 * d + 1 ∧ z = q) := by
  have hp := odd_product h
  refine ⟨Nat.mul_le_mul hp hz, fun he => ⟨?_, ?_⟩⟩
  · by_contra he'
    have hl := even_product (x := x) (y := y) (d := d) (by omega)
    have ha := Nat.mul_le_mul hl hz
    have hb : d * d * q < d * (d + 1) * q :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (by omega) hd) hq
    exact (ne_of_lt (ha.trans_lt hb)) he
  · by_contra he'
    have ha := Nat.mul_le_mul_right z hp
    have hb : d * (d + 1) * z < d * (d + 1) * q :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    exact (ne_of_lt (ha.trans_lt hb)) he

def nomY (t b : ℕ) (i : Fin 3) := b + if i = 1 then 2*t else 0

def nomZ (t : ℕ) (i j : Fin 3) := (if i = 2 then 3*t+1 else 0) +
  (if j = 2 then t+1 else 0)

/-- a,b,r count ordinary goods; i,j own z,w. At equality no zero entry is used. -/
theorem nominal {t a b r : ℕ} (ht : 0 < t) (hs : a + b + r = 2*t+1) (i j : Fin 3) :
    a * nomY t b i * nomZ t i j ≤ cap t ∧
    (a * nomY t b i * nomZ t i j = cap t → r = 0 ∧ i ≠ 0 ∧ j = 2) := by
  by_cases hi : i = 2
  · have hu : a + nomY t b i ≤ 2*t+1 := by simp [nomY, hi]; omega
    have hv : nomZ t i j ≤ 4*t+2 := by unfold nomZ; split_ifs <;> omega
    obtain ⟨h1,h2⟩ := product_bound ht (by omega : 0 < 4*t+2) hu hv
    refine ⟨h1, fun he => ?_⟩
    obtain ⟨h3,h4⟩ := h2 he
    simp [nomY, hi] at h3
    unfold nomZ at h4
    split_ifs at h4 <;> omega
  · have hu : a + nomY t b i ≤ 2*(2*t)+1 := by unfold nomY; split_ifs <;> omega
    have hv : nomZ t i j ≤ t+1 := by unfold nomZ; split_ifs <;> omega
    have eq : cap t = 2*t*(2*t+1)*(t+1) := by unfold cap; ring
    rw [eq]
    obtain ⟨h1,h2⟩ := product_bound (by omega : 0 < 2*t) (by omega : 0 < t+1) hu hv
    refine ⟨h1, fun he => ?_⟩
    obtain ⟨h3,h4⟩ := h2 he
    unfold nomY at h3
    unfold nomZ at h4
    split_ifs at h3 h4 <;> omega

def eps (t : ℕ) : ℝ := 1 / (1024 * ((t : ℝ) + 1)^3)

theorem eps_bounds (t : ℕ) : 0 < eps t ∧ eps t ≤ 1 := by
  unfold eps
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < 1024 * ((t : ℝ) + 1)^3)).mpr
    have h : (1 : ℝ)^3 ≤ ((t : ℝ) + 1)^3 :=
      pow_le_pow_left₀ zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) t]) 3
    linarith

theorem change_one {a b x y R δ : ℝ} (h : a ≤ b + δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ R) (hy' : y ≤ R) (hδ : 0 ≤ δ) :
    a * x * y ≤ b * x * y + δ * R * R := by
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hx) hy
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hx' hδ) hy' hy
    (mul_nonneg hδ (hx.trans hx'))
  linarith only [h1,h2]

theorem small_shift {t a b c : ℕ} (h : a * b * c < cap t)
    (ha : a ≤ 4*(t+1)) (hb : b ≤ 4*(t+1)) (hc : c ≤ 4*(t+1))
    {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hax : x ≤ a + 3*((t : ℝ)+1)*eps t)
    (hby : y ≤ b + 3*((t : ℝ)+1)*eps t)
    (hcz : z ≤ c + 3*((t : ℝ)+1)*eps t) :
    x * y * z < cap t := by
  let k : ℝ := t + 1
  let R := 8 * k
  let δ := 3 * k * eps t
  have hk : 0 < k := by unfold k; positivity
  have hδ : 0 ≤ δ := mul_nonneg (by positivity) (eps_bounds t).1.le
  have hδ' : δ ≤ 3*k := by
    unfold δ
    exact mul_le_of_le_one_right (by positivity) (eps_bounds t).2
  have ha' : (a:ℝ) ≤ 4*k := by unfold k; exact_mod_cast ha
  have hb' : (b:ℝ) ≤ 4*k := by unfold k; exact_mod_cast hb
  have hc' : (c:ℝ) ≤ 4*k := by unfold k; exact_mod_cast hc
  change x ≤ a + δ at hax
  change y ≤ b + δ at hby
  change z ≤ c + δ at hcz
  have haR : (a:ℝ) ≤ R := by unfold R; linarith
  have hbR : (b:ℝ) ≤ R := by unfold R; linarith
  have hyR : y ≤ R := by unfold R; linarith
  have hzR : z ≤ R := by unfold R; linarith
  have h1 := change_one hax hy hz hyR hzR hδ
  have h2 := change_one hby (Nat.cast_nonneg (α := ℝ) a) hz haR hzR hδ
  have h3 := change_one hcz (Nat.cast_nonneg (α := ℝ) a)
    (Nat.cast_nonneg (α := ℝ) b) haR hbR hδ
  have h4 : (a:ℝ)*b*c + 1 ≤ cap t := by exact_mod_cast h
  have h5 : 3 * (δ * R * R) < 1 := by
    change 3 * (3*k*(1/(1024*k^3)) * (8*k) * (8*k)) < 1
    field_simp
    norm_num
  linarith only [h1, h2, h3, h4, h5]

end PositionFair.Family

