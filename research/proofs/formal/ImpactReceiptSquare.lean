import ImpactReceiptFloor

/-! Grid enclosure of a nonnegative real whose square belongs to a quadratic field.
This includes heat rates that have degree four over the rational numbers. -/
namespace Kasumi.Impact.Envelope.Receipt
open Radical

def locatesRoot (d : ℕ) (x : Pair) (D e : ℤ) (g : Grid) : Bool :=
  let a := sub (Surd.scale (e*e) x) (whole (D*g.left*g.left))
  let b := sub (whole (D*g.right*g.right)) (Surd.scale (e*e) x)
  decide (0 < D ∧ 0 < e ∧ 0 ≤ g.left) &&
    (if g.left = g.right then zero d a else
      decide (g.left+1 = g.right) && pos d a && pos d b)

variable {d : ℕ} {x : Pair} {D e v u : ℤ} {g : Grid}

theorem root_bracket {y : ℝ} (hy : 0 ≤ y) (he : y^2 * D = lift d x)
    (h : locatesRoot d x D e g = true) : Bracket y e g := by
  simp only [locatesRoot,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hd,hp,hg⟩,h⟩ := h
  have hD : 0 < (D:ℝ) := Int.cast_pos.mpr hd
  have hP : 0 < (e:ℝ) := Int.cast_pos.mpr hp
  have hG : 0 ≤ (g.left:ℝ) := Int.cast_nonneg.mpr hg
  have hz := mul_nonneg hy hP.le
  refine ⟨hp,?_⟩
  split at h
  next heq =>
    simp only [zero_iff,lift_sub,lift_whole,Surd.lift_scale,Int.cast_mul,← he] at h
    have hx : (y*e)^2 = (g.left:ℝ)^2 :=
      mul_right_cancel₀ hD.ne' (by linarith)
    have hy' : y*e = (g.left:ℝ) := by nlinarith
    rw [hy',Int.floor_intCast,Int.ceil_intCast,heq]
    exact ⟨rfl,rfl⟩
  next =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,pos_iff,lift_sub,lift_whole,
      Surd.lift_scale,Int.cast_mul,← he] at h
    obtain ⟨⟨hn,ha⟩,hb⟩ := h
    have h1 : (g.left:ℝ)^2 < (y*e)^2 :=
      lt_of_mul_lt_mul_right (by linarith only [ha]) hD.le
    have h2 : (y*e)^2 < (g.right:ℝ)^2 :=
      lt_of_mul_lt_mul_right (by linarith only [hb]) hD.le
    have hl : (g.left:ℝ) < y*e := by nlinarith
    rw [← hn,Int.cast_add,Int.cast_one] at h2
    have hr : y*e < (g.left:ℝ)+1 := by nlinarith
    rw [← hn]
    exact ⟨Int.floor_eq_iff.mpr ⟨hl.le,hr⟩,Int.ceil_eq_iff.mpr
      ⟨by push_cast; linarith,by push_cast; exact hr.le⟩⟩

def rateCheck (a b : ℤ) (d : ℕ) (x : Pair) (D e : ℤ) (g : Grid) : Bool :=
  decide (0 < a ∧ 0 < b ∧ 0 < D) && nonneg d x &&
    locatesRoot d (Surd.scale a (mul d x x)) (b*D*D) e g

variable {a b : ℤ} {data : List Row} {l r : Fin data.length}

theorem rate_check (h : rateCheck a b d x D e g = true) :
    Bracket (Real.sqrt (value b a) * (lift d x / (D:ℝ))) e g := by
  simp only [rateCheck,Bool.and_eq_true,decide_eq_true_eq,nonneg_iff] at h
  obtain ⟨⟨⟨ha,hb,hd⟩,hx⟩,hc⟩ := h
  have hD : 0 < (D:ℝ) := Int.cast_pos.mpr hd
  have hB : 0 < (b:ℝ) := Int.cast_pos.mpr hb
  apply root_bracket (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hx hD.le)) _ hc
  rw [mul_pow,Real.sq_sqrt (value_pos hb ha).le,Surd.lift_scale,lift_mul,value]
  push_cast
  field_simp
  ring

def aDiff (data : List Row) (l r : Fin data.length) := (data.get r).P - (data.get l).P
def bDiff (data : List Row) (l r : Fin data.length) := (data.get l).τ - (data.get r).τ

theorem flux_value (hd : 0 < D) (data : List Row) (l r : Fin data.length) :
    flux (table D data) l r = Real.sqrt (value (bDiff data l r) (aDiff data l r)) := by
  simp only [flux,table,reading,value_sub,bDiff,aDiff]
  unfold value
  rw [div_div_div_cancel_right₀ (Int.cast_pos.mpr hd).ne']

theorem mass_grid (hd : 0 < D) (h :
    rateCheck (aDiff data l r) (bDiff data l r) 0 (whole 1) 1 e g = true) :
    Bracket (flux (table D data) l r) e g := by
  rw [flux_value hd]
  simpa [lift_whole] using rate_check h

theorem simple_rate (hd : 0 < D) (h :
    rateCheck (aDiff data l r) (bDiff data l r) 0 (whole ((data.get r).U-u)) D e g = true) :
    Bracket (flux (table D data) l r * ((table D data r).U-value D u)) e g := by
  rw [flux_value hd]
  change Bracket (_ * (value D (data.get r).U - value D u)) e g
  rw [value_sub]
  simpa only [lift_whole] using rate_check h

def surdRate {n : ℕ} (a b D v : ℤ) (w : Surd.Witness n) (e : ℤ) (g : Grid) :=
  decide (0 < D ∧ 0 < w.E) &&
    rateCheck a b w.d (sub (whole (v*w.E)) (Surd.scale D w.u)) (D*w.E) e g

theorem surd_rate {w : Surd.Witness data.length}
    (h : surdRate (aDiff data l r) (bDiff data l r) D (data.get r).U w e g = true) :
    Bracket (flux (table D data) l r * ((table D data r).U-Surd.energy w)) e g := by
  rw [surdRate,Bool.and_eq_true,decide_eq_true_eq] at h
  have hd : 0 < (D:ℝ) := Int.cast_pos.mpr h.1.1
  have hw : 0 < (w.E:ℝ) := Int.cast_pos.mpr h.1.2
  have hb := rate_check h.2
  simp only [lift_sub,lift_whole,Surd.lift_scale,Int.cast_mul] at hb
  rw [flux_value h.1.1]
  convert hb using 2
  change value D (data.get r).U - Surd.energy w = _
  rw [value,Surd.energy]
  field_simp

def surdWork {n : ℕ} (D v : ℤ) (w : Surd.Witness n) (e : ℤ) (g : Grid) :=
  decide (0 < D ∧ 0 < w.E) &&
    locates w.d (sub (Surd.scale D w.u) (whole (v*w.E))) (D*w.E) e g

theorem surd_work {n : ℕ} {w : Surd.Witness n} (h : surdWork D v w e g = true) :
    Bracket (Surd.energy w - value D v) e g := by
  rw [surdWork,Bool.and_eq_true,decide_eq_true_eq] at h
  have hd : 0 < (D:ℝ) := Int.cast_pos.mpr h.1.1
  have hw : 0 < (w.E:ℝ) := Int.cast_pos.mpr h.1.2
  have hb := locates_sound h.2
  simp only [lift_sub,lift_whole,Surd.lift_scale,Int.cast_mul] at hb
  convert hb using 1
  rw [value,Surd.energy]
  field_simp
  ring

theorem rational_energy (h : locates 0 (whole v) D e g = true) :
    Bracket (value D v) e g := by
  simpa only [lift_whole] using locates_sound h

structure Outputs where
  mass : Grid
  energyLow : Grid
  energyHigh : Grid
  workLow : Grid
  workHigh : Grid
  rateLow : Grid
  rateHigh : Grid

structure Located {ι : Type*} (A : ι → Reading) (l r : ι) (L H : ℝ) (e : ℤ) (o : Outputs) : Prop where
  mass : Bracket (flux A l r) e o.mass
  energyLow : Bracket L e o.energyLow
  energyHigh : Bracket H e o.energyHigh
  workLow : Bracket (L - (A l).U) e o.workLow
  workHigh : Bracket (H - (A l).U) e o.workHigh
  rateLow : Bracket (flux A l r * ((A r).U - H)) e o.rateLow
  rateHigh : Bracket (flux A l r * ((A r).U - L)) e o.rateHigh

theorem stored_values {ι : Type*} {A : ι → Reading} {l r : ι}
    {Eligible : (Plane → ℝ) → Prop} {L H : ℝ} (hw : Range A l r Eligible L H) (y : ℝ) :
    (∃ F, Eligible F ∧ Reads A F ∧ stored A l r F = y) ↔
      y ∈ spread (L - (A l).U) (H - (A l).U) := by
  have h : y ∈ spread (L - (A l).U) (H - (A l).U) ↔ y + (A l).U ∈ spread L H := by
    simp only [spread,sub_left_inj]
    split
    · rw [Set.mem_singleton_iff,Set.mem_singleton_iff,eq_sub_iff_add_eq]
    rw [Set.mem_Ioo,Set.mem_Ioo]
    exact and_congr sub_lt_iff_lt_add lt_sub_iff_add_lt
  rw [h,← hw.exactValue]
  constructor
  · rintro ⟨F,hF,hr,rfl⟩
    exact ⟨F,hF,hr,by rw [stored,(hr l).1,sub_add_cancel]⟩
  rintro ⟨F,hF,hr,he⟩
  exact ⟨F,hF,hr,by rw [stored,(hr l).1,he,add_sub_cancel_right]⟩

end Kasumi.Impact.Envelope.Receipt
#print axioms Kasumi.Impact.Envelope.Receipt.root_bracket
#print axioms Kasumi.Impact.Envelope.Receipt.rate_check
#print axioms Kasumi.Impact.Envelope.Receipt.flux_value
#print axioms Kasumi.Impact.Envelope.Receipt.mass_grid
#print axioms Kasumi.Impact.Envelope.Receipt.simple_rate
#print axioms Kasumi.Impact.Envelope.Receipt.surd_rate
#print axioms Kasumi.Impact.Envelope.Receipt.surd_work
#print axioms Kasumi.Impact.Envelope.Receipt.rational_energy
#print axioms Kasumi.Impact.Envelope.Receipt.stored_values
