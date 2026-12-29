import ImpactReceiptSensor

/-! Directed rounding checked against the integer data. Each end may be in a
different quadratic field. The two tests use no comparisons between fields. -/
namespace Kasumi.Impact.Envelope.Receipt
open Radical

/-- An exact grid hit has equal left and right indices. Otherwise they
must be consecutive and both inequalities must be strict. -/
structure Grid where
  left : ℤ
  right : ℤ

def locates (d : ℕ) (x : Pair) (D e : ℤ) (g : Grid) : Bool :=
  let a := sub (Surd.scale e x) (whole (D*g.left))
  let b := sub (whole (D*g.right)) (Surd.scale e x)
  decide (0 < D ∧ 0 < e) &&
    (if g.left = g.right then zero d a else
      decide (g.left+1 = g.right) && pos d a && pos d b)

def Bracket (x : ℝ) (e : ℤ) (g : Grid) :=
  0 < e ∧ ⌊x*e⌋ = g.left ∧ ⌈x*e⌉ = g.right

variable {d : ℕ} {x : Pair} {D e v u : ℤ} {g : Grid}

theorem locates_sound (h : locates d x D e g = true) :
    Bracket (lift d x / (D : ℝ)) e g := by
  simp only [locates,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hd,he⟩,h⟩ := h
  have hp : 0 < (D:ℝ) := Int.cast_pos.mpr hd
  refine ⟨he,?_⟩
  split at h
  next heq =>
    simp only [zero_iff,lift_sub,lift_whole,Surd.lift_scale,Int.cast_mul] at h
    have hx : lift d x / (D:ℝ) * e = g.left := by
      rw [div_mul_eq_mul_div, div_eq_iff hp.ne']
      linarith
    rw [hx,Int.floor_intCast,Int.ceil_intCast,heq]
    exact ⟨rfl,rfl⟩
  next =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,pos_iff,lift_sub,lift_whole,
      Surd.lift_scale,Int.cast_mul] at h
    obtain ⟨⟨hn,ha⟩,hb⟩ := h
    have h1 : (g.left:ℝ) < lift d x / (D:ℝ) * e := by
      rw [div_mul_eq_mul_div,lt_div_iff₀ hp]
      linarith
    have h2 : lift d x / (D:ℝ) * e < g.right := by
      rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
      linarith
    rw [← hn,Int.cast_add,Int.cast_one] at h2
    rw [← hn]
    exact ⟨Int.floor_eq_iff.mpr ⟨h1.le,h2⟩,Int.ceil_eq_iff.mpr
      ⟨by push_cast; linarith,by push_cast; exact h2.le⟩⟩

def simpleGrid (D v u e : ℤ) (g : Grid) : Bool := locates 0 (whole (v-u)) D e g

theorem simple_grid (h : simpleGrid D v u e g = true) :
    Bracket (value D v - value D u) e g := by
  rw [value_sub]
  simpa only [lift_whole] using locates_sound (d := 0) (x := whole (v-u)) (D := D) h

def surdGrid {n : ℕ} (D v : ℤ) (w : Surd.Witness n) (e : ℤ) (g : Grid) :=
  decide (0 < D ∧ 0 < w.E) &&
    locates w.d (sub (whole (v*w.E)) (Surd.scale D w.u)) (D*w.E) e g

theorem surd_grid {n : ℕ} {w : Surd.Witness n} (h : surdGrid D v w e g = true) :
    Bracket (value D v - Surd.energy w) e g := by
  rw [surdGrid,Bool.and_eq_true,decide_eq_true_eq] at h
  have hd : 0 < (D:ℝ) := Int.cast_pos.mpr h.1.1
  have hw : 0 < (w.E:ℝ) := Int.cast_pos.mpr h.1.2
  have hb := locates_sound h.2
  simp only [lift_sub,lift_whole,Surd.lift_scale,Int.cast_mul] at hb
  convert hb using 1
  rw [value,Surd.energy]
  field_simp

theorem bracket_left {x : ℝ} {i : ℤ} (hb : Bracket x e g) :
    value e i ≤ x ↔ i ≤ g.left := by
  have he : 0 < (e:ℝ) := Int.cast_pos.mpr hb.1
  rw [value,div_le_iff₀ he,← hb.2.1,Int.le_floor]

theorem bracket_right {x : ℝ} {i : ℤ} (hb : Bracket x e g) :
    x ≤ value e i ↔ g.right ≤ i := by
  have he : 0 < (e:ℝ) := Int.cast_pos.mpr hb.1
  rw [value,le_div_iff₀ he,← hb.2.2,Int.ceil_le]

theorem bracket_tight {x : ℝ} (hb : Bracket x e g) :
    x - value e g.left < value e 1 ∧ value e g.right - x < value e 1 := by
  have he : 0 < (e:ℝ) := Int.cast_pos.mpr hb.1
  have h1 := Int.lt_floor_add_one (x*e)
  have h2 := Int.ceil_lt_add_one (x*e)
  rw [hb.2.1] at h1
  rw [hb.2.2] at h2
  unfold value
  rw [Int.cast_one,sub_lt_iff_lt_add,← add_div,lt_div_iff₀ he,sub_lt_iff_lt_add,
    div_lt_iff₀ he,add_mul,div_mul_cancel₀ _ he.ne']
  exact ⟨by linarith,by linarith⟩

end Kasumi.Impact.Envelope.Receipt
#print axioms Kasumi.Impact.Envelope.Receipt.locates_sound
#print axioms Kasumi.Impact.Envelope.Receipt.simple_grid
#print axioms Kasumi.Impact.Envelope.Receipt.surd_grid
#print axioms Kasumi.Impact.Envelope.Receipt.bracket_left
#print axioms Kasumi.Impact.Envelope.Receipt.bracket_right
#print axioms Kasumi.Impact.Envelope.Receipt.bracket_tight
