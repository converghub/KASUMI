import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact support selection for clipped arrays. Coordinates are in pitches. -/
namespace Kasumi.FoldedWall
noncomputable section

def choose (last : ℤ) (x : ℝ) : ℤ :=
  max 0 (min last ⌊x + 1 / 2⌋)

theorem range (last : ℤ) (hl : 0 ≤ last) (x : ℝ) :
    0 ≤ choose last x ∧ choose last x ≤ last := by
  exact ⟨le_max_left _ _, max_le hl (min_le_left _ _)⟩

theorem nearest {last i : ℤ} {x : ℝ} (hi : 0 ≤ i) (hl : i ≤ last)
    (hx : |x - i| < 1 / 2) : choose last x = i := by
  rw [abs_lt] at hx
  have h : ⌊x + 1 / 2⌋ = i :=
    Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  simp only [choose, h, min_eq_right hl, max_eq_right hi]

theorem guarded {last i : ℤ} {x y a e : ℝ}
    (hi : 0 ≤ i) (hl : i ≤ last) (ha : |x - i| ≤ a)
    (he : |y - x| ≤ e) (gap : a + e < 1 / 2) : choose last y = i := by
  apply nearest hi hl
  rw [abs_le] at ha he
  rw [abs_lt]
  constructor <;> linarith

theorem sharp : |(7 / 20 : ℝ) - (0 : ℤ)| ≤ 7 / 20 ∧
    |(1 / 2 : ℝ) - 7 / 20| ≤ 3 / 20 ∧ choose 1 (1 / 2) ≠ 0 := by
  have h : ⌊(1/2 : ℝ) + 1/2⌋ = (1:ℤ) :=
    Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  norm_num [choose,h,abs_le]

variable {A : Type*}

def allowed (last i : A → ℤ) : Prop :=
  ∀ k, 0 ≤ i k ∧ i k ≤ last k

/-- Each image may have its own shape, holes and disconnected components.
Only the support in coordinates with a competitor matters. -/
def localSupport (last : A → ℤ) (hit : (A → ℤ) → Prop) (x a : A → ℝ) : Prop :=
  ∀ i, allowed last i → hit i → ∀ k, 0 < last k → |x k - i k| ≤ a k

theorem forced {last : A → ℤ} {hit : (A → ℤ) → Prop} {x y a e : A → ℝ}
    (hs : localSupport last hit x a)
    (he : ∀ k, 0 < last k → |y k - x k| ≤ e k)
    (margin : ∀ k, 0 < last k → a k + e k < 1 / 2)
    {i : A → ℤ} (hi : allowed last i) (hh : hit i) :
    (fun k => choose (last k) (y k)) = i := by
  funext k
  obtain ⟨p,q⟩ := hi k
  rcases eq_or_lt_of_le (p.trans q) with m|m
  · have h := range (last k) (p.trans q) (y k)
    omega
  · exact guarded p q (hs i hi hh k m) (he k m) (margin k m)

theorem fold {last : A → ℤ} {hit : (A → ℤ) → Prop} {x y a e : A → ℝ}
    (hl : ∀ k, 0 ≤ last k)
    (hs : localSupport last hit x a)
    (he : ∀ k, 0 < last k → |y k - x k| ≤ e k)
    (margin : ∀ k, 0 < last k → a k + e k < 1 / 2) :
    (∃ i, allowed last i ∧ hit i) ↔ hit (fun k => choose (last k) (y k)) := by
  constructor
  · rintro ⟨i,hi,hh⟩
    rwa [forced hs he margin hi hh]
  · exact fun h => ⟨_,fun k => range _ (hl k) _, h⟩

/-- A different image cannot contain even a point less than the
    remaining clearance away, coordinatewise. -/
theorem clearance {last i : A → ℤ} {x y z a e gap : A → ℝ}
    (hi : allowed last i) (hd : (fun k => choose (last k) (y k)) ≠ i)
    (hs : ∀ k, 0 < last k → |z k - i k| ≤ a k)
    (he : ∀ k, 0 < last k → |y k - x k| ≤ e k)
    (hm : ∀ k, 0 < last k → a k + e k + gap k ≤ 1 / 2) :
    ∃ k, 0 < last k ∧ gap k ≤ |z k - x k| := by
  by_contra bad
  apply hd
  funext k
  obtain ⟨p,q⟩ := hi k
  rcases eq_or_lt_of_le (p.trans q) with m|m
  · have h := range (last k) (p.trans q) (y k)
    omega
  have ht : |z k - x k| < gap k := lt_of_not_ge (fun h => bad ⟨k, m, h⟩)
  have ha := hs k m
  have hb := he k m
  have hc := hm k m
  rw [abs_le] at ha hb
  rw [abs_lt] at ht
  apply nearest p q
  rw [abs_lt]
  constructor <;> linarith

/-- In the dense example, cell centres are half-integral and the radius
    is 7/5 mesh spacings. In twice-centre units the squared cutoff is 196/25. -/
def core (i j : ℤ) : Prop := i = 4*j+1 ∨ i = 4*j+2

def sq (i j : ℤ) : ℤ := (2*i - 8*j - 3)^2

theorem low (i j : ℤ) : 1 ≤ sq i j := by
  have h : 2*i - 8*j - 3 ≤ -1 ∨ 1 ≤ 2*i - 8*j - 3 := by omega
  unfold sq
  rcases h with h|h <;> nlinarith

theorem one {i j : ℤ} : sq i j ≤ 7 ↔ core i j := by
  unfold sq core
  constructor
  · intro h
    have l : -3 < 2*i - 8*j - 3 := by
      by_contra! hh
      nlinarith
    have r : 2*i - 8*j - 3 < 3 := by
      by_contra! hh
      nlinarith
    omega
  · rintro (rfl | rfl) <;> nlinarith

theorem exact_core {x y z i j k : ℤ} :
    25*(sq x i + sq y j + sq z k) ≤ 196 ↔ core x i ∧ core y j ∧ core z k := by
  constructor
  · intro h
    have hx := low x i
    have hy := low y j
    have hz := low z k
    rw [← one, ← one, ← one]
    omega
  · unfold core sq
    rintro ⟨(rfl|rfl), (rfl|rfl), (rfl|rfl)⟩ <;> nlinarith

theorem separated {x y i j : ℤ} (hx : core x i) (hy : core y j) (hne : i ≠ j) :
    3 ≤ |x-y| := by
  unfold core at hx hy
  rw [le_abs]
  omega

end
end Kasumi.FoldedWall
#print axioms Kasumi.FoldedWall.range
#print axioms Kasumi.FoldedWall.nearest
#print axioms Kasumi.FoldedWall.guarded
#print axioms Kasumi.FoldedWall.sharp
#print axioms Kasumi.FoldedWall.forced
#print axioms Kasumi.FoldedWall.fold
#print axioms Kasumi.FoldedWall.clearance
#print axioms Kasumi.FoldedWall.low
#print axioms Kasumi.FoldedWall.one
#print axioms Kasumi.FoldedWall.exact_core
#print axioms Kasumi.FoldedWall.separated
