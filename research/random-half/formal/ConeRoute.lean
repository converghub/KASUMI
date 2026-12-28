import ConeBase

/-! A unit source starts at (a,b). At distance d downstream the
horizontal flow covers d+1 rows. A triangular vertical profile makes
the transitions locally conservative. -/
noncomputable section
namespace Kasumi.Grid.Cone

/-- Horizontal flow at boundary x, in row i. -/
def fanH (a b i x : ℕ) : ℝ :=
  if b < x ∧ a ≤ i ∧ i+b < a+x then ((↑(x-b) : ℝ))⁻¹ else 0

/-- Vertical transfer at boundary y, in column j. -/
def fanV (a b y j : ℕ) : ℝ :=
  if b ≤ j ∧ a ≤ y ∧ y+b ≤ a+j then
    (↑(y-a) : ℝ) / (↑(j-b) : ℝ) / ((↑(j-b) : ℝ)+1)
  else 0

private theorem spread_step (d t : ℕ) (hd : 0 < d) :
    ((d:ℝ)+1)⁻¹ - (d:ℝ)⁻¹ +
      (((t:ℝ)+1) / (d:ℝ) / ((d:ℝ)+1) - t / (d:ℝ) / ((d:ℝ)+1)) = 0 := by
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hp' : 0 < (d:ℝ)+1 := by positivity
  field_simp
  ring

theorem fan_div (a b i j : ℕ) :
    fanH a b i (j+1) - fanH a b i j +
      (fanV a b (i+1) j - fanV a b i j) =
      if i = a ∧ j = b then 1 else 0 := by
  unfold fanH fanV
  rcases lt_trichotomy j b with h|h|h
  · simp only [if_neg (show ¬ (i = a ∧ j = b) by omega)]
    split_ifs <;> first | omega | norm_num
  · subst j
    simp only [Nat.sub_self,Nat.cast_zero,div_zero,zero_div,ite_self,sub_zero,add_zero,
      Nat.add_sub_cancel_left,Nat.cast_one,inv_one,and_true]
    split_ifs <;> first | omega | norm_num
  have hd : 0 < j-b := by omega
  rw [if_neg (show ¬ (i = a ∧ j = b) by omega)]
  by_cases hai : i < a
  · split_ifs <;> first | omega | norm_num [show i+1-a = 0 by omega]
  rw [show j+1-b = j-b+1 by omega,show i+1-a = i-a+1 by omega,
    Nat.cast_add,Nat.cast_add,Nat.cast_one]
  rcases lt_trichotomy (i-a) (j-b) with ht|ht|ht
  · rw [if_pos (by omega),if_pos (by omega),if_pos (by omega),if_pos (by omega)]
    exact spread_step _ _ hd
  · rw [if_pos (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),ht,
      div_self (Nat.cast_pos.mpr hd).ne', one_div]
    ring
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    ring


/-- Tilt from the top or bottom toward the interior to avoid any
external edge. The same width m then works for all initial rows. -/
def leftH (m a b i x : ℕ) : ℝ :=
  if a < m then fanH a b i x else fanH (2*m-1-a) b (2*m-1-i) x

def leftV (m a b y j : ℕ) : ℝ :=
  if a < m then fanV a b y j else -fanV (2*m-1-a) b (2*m-y) j

theorem left_div {m a i : ℕ} (ha : a < 2*m) (hi : i < 2*m) (b j : ℕ) :
    leftH m a b i (j+1) - leftH m a b i j +
      (leftV m a b (i+1) j - leftV m a b i j) =
      if i = a ∧ j = b then 1 else 0 := by
  unfold leftH leftV
  by_cases h : a < m
  · simpa only [if_pos h] using fan_div a b i j
  simp only [if_neg h]
  rw [neg_sub_neg,show 2*m-(i+1) = 2*m-1-i by omega,show 2*m-i = 2*m-1-i+1 by omega,
    fan_div]
  have he : (2*m-1-i = 2*m-1-a) ↔ i = a := by omega
  simp only [he]

def H (m a b i x : ℕ) : ℝ := leftH m a b i (min x (2*m-x))

def V (m a b y j : ℕ) : ℝ :=
  if j < m then leftV m a b y j else -leftV m a b y (2*m-1-j)

theorem H_wall (m a b i : ℕ) : H m a b i 0 = 0 ∧ H m a b i (2*m) = 0 := by
  unfold H leftH fanH
  simp

theorem V_wall {m a j : ℕ} (ha : a < 2*m) (hj : j < 2*m) (b : ℕ) :
    V m a b 0 j = 0 ∧ V m a b (2*m) j = 0 := by
  have bottom {i x : ℕ} (h : i < m) (h' : x < m) : fanV i b (2*m) x = 0 := by
    exact if_neg (by omega)
  have top (i x : ℕ) : fanV i b 0 x = 0 := by simp [fanV]
  by_cases h : a < m <;> by_cases h' : j < m
  · simp only [V,if_pos h',leftV,if_pos h,top,bottom h h',and_self]
  · simp only [V,if_neg h',leftV,if_pos h,top,bottom h (show 2*m-1-j < m by omega),
      neg_zero,and_self]
  · simp only [V,if_pos h',leftV,if_neg h,Nat.sub_zero,Nat.sub_self,top,
      bottom (show 2*m-1-a < m by omega) h',neg_zero,and_self]
  · simp only [V,if_neg h',leftV,if_neg h,Nat.sub_zero,Nat.sub_self,top,
      bottom (show 2*m-1-a < m by omega) (show 2*m-1-j < m by omega),neg_zero,and_self]

theorem route_div {m a i j : ℕ} (ha : a < 2*m) (hi : i < 2*m) (hj : j < 2*m) (b : ℕ) :
    H m a b i (j+1) - H m a b i j + (V m a b (i+1) j - V m a b i j) =
      if j < m then (if i = a ∧ j = b then 1 else 0)
      else -(if i = a ∧ 2*m-1-j = b then 1 else 0) := by
  unfold H V
  by_cases h : j < m
  · simp only [if_pos h,min_eq_left (show j+1 ≤ 2*m-(j+1) by omega),
      min_eq_left (show j ≤ 2*m-j by omega),left_div ha hi]
  simp only [if_neg h,min_eq_right (show 2*m-(j+1) ≤ j+1 by omega),
    min_eq_right (show 2*m-j ≤ j by omega)]
  rw [show 2*m-(j+1) = 2*m-1-j by omega,show 2*m-j = 2*m-1-j+1 by omega,
    ← left_div ha hi b (2*m-1-j)]
  ring

end Kasumi.Grid.Cone
