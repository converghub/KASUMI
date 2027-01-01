import transmission_particle

/-! The gas–water and water–solid contacts are free to move. Absolute
time must be restored in the second slab's uniform left state. -/
noncomputable section
namespace Kasumi.Transmission
open Set

def gasLeft (d : Problem) : Trace := ⟨d.gas,d.p,jump d.gas 1 d.p⟩

variable {d : Problem} (u : Run d)

def before (t : ℝ) := place (gasLeft d) (early u) t
def after (t x : ℝ) :=
  place (gasLeft d) (late u) t x + (gasLeft d).u*crossing u

theorem positions_meet (x : ℝ) : before u (crossing u) x = after u 0 x := by
  unfold before after place
  rw [crossing_trace]
  ring

theorem injective_before {t : ℝ} (ht : t ∈ Icc 0 (crossing u)) :
    StrictMono (before u t) :=
  increasing (glued u).1 (first_order u ht.1 ht.2)

theorem injective_after {t : ℝ} (ht : t ∈ Icc 0 (returning u)) :
    StrictMono (after u t) := fun _ _ h =>
  add_lt_add_right (increasing (glued u).2 (second_order u ht.1 ht.2) h) _

theorem ramp_on {x z : ℝ} (h : z ≤ x) : ramp x z = x-z := max_eq_left (sub_nonneg.mpr h)
theorem ramp_off {x z : ℝ} (h : x ≤ z) : ramp x z = 0 := max_eq_right (sub_nonpos.mpr h)

theorem first_position {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : 0 ≤ x) :
    before u t x = J d.water u.q * x + surfaceVelocity u * t +
      (1-J d.water u.q) * ramp x (speed d.water 1 u.q*t) := by
  obtain ⟨hs,he,_⟩ := rankine_hugoniot d.gas d.incident.le u.first.1
  have hm := u.first.2
  unfold sumJump at hm
  have hz : -speed d.gas d.p u.q * t ≤ x := by
    rw [neg_mul]
    exact (neg_nonpos.mpr (mul_nonneg hs.le ht)).trans hx
  simp only [before,place,gasLeft,weighted,early,gasFront,waterline,contact,reflected,
    forward,stretch,point,surfaceVelocity,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    zero_mul,zero_add,add_zero,J_base,ramp_on hz,ramp_on hx]
  linear_combination -t * he - t * hm

theorem second_position {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : 0 ≤ x) (hL : x ≤ d.L) :
    after u t x = J d.water u.q * x + surfaceVelocity u * (crossing u+t) +
      (J d.water u.r-J d.water u.q) * ramp x (d.L-speed d.water u.q u.r*t) := by
  obtain ⟨hs,he,_⟩ := rankine_hugoniot d.gas d.incident.le u.first.1
  have hm := u.first.2
  unfold sumJump at hm
  have hz : -speed d.gas d.p u.q * crossing u + -speed d.gas d.p u.q*t ≤ x := by
    rw [neg_mul,neg_mul]
    exact (add_nonpos (neg_nonpos.mpr (mul_nonneg hs.le (times u).1.le))
      (neg_nonpos.mpr (mul_nonneg hs.le ht))).trans hx
  have hb : x ≤ d.L + speed d.solid 1 u.r*t :=
    hL.trans (le_add_of_nonneg_right (mul_nonneg
      (rankine_hugoniot d.solid le_rfl (d.incident.trans (u.first.1.trans u.second.1))).1.le ht))
  simp only [after,place,gasLeft,weighted,late,gasFront,waterline,contact,reflected,
    forward,stretch,point,surfaceVelocity,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    zero_mul,zero_add,add_zero,J_base,ramp_on hz,ramp_on hx,ramp_off hL,ramp_off hb]
  rw [neg_mul (speed d.water u.q u.r),← sub_eq_add_neg]
  linear_combination -(crossing u+t) * he - (crossing u+t) * hm

theorem contact_paths {s t : ℝ} (hs : s ∈ Icc 0 (crossing u))
    (ht : t ∈ Icc 0 (returning u)) :
    before u s 0 = surfaceVelocity u * s ∧ before u s d.L = d.L ∧
    after u t 0 = surfaceVelocity u * (crossing u+t) ∧
    after u t d.L = d.L + contactVelocity u * t := by
  have hq := d.incident.trans u.first.1
  obtain ⟨hw,he,_⟩ := rankine_hugoniot d.water le_rfl hq
  rw [J_base] at he
  obtain ⟨hr,hf,_⟩ := rankine_hugoniot d.water hq.le u.second.1
  have hm := u.second.2
  unfold sumJump at hm
  have hg := (mul_le_mul_of_nonneg_left hs.2 hw.le).trans_eq (times u).2.2.1
  have hk := (mul_le_mul_of_nonneg_left ht.2 hr.le).trans_eq (times u).2.2.2
  have hl : J d.water u.q*d.L + jump d.water 1 u.q*crossing u = d.L := by
    linear_combination -crossing u * he + (J d.water u.q-1) * (-(times u).2.2.1)
  refine ⟨?_,?_,?_,?_⟩
  · rw [first_position u hs.1 le_rfl,ramp_off (mul_nonneg hw.le hs.1)]
    ring
  · rw [first_position u hs.1 d.thickness.le,ramp_on hg,surfaceVelocity]
    linear_combination -s * he
  · rw [second_position u ht.1 le_rfl d.thickness.le,ramp_off (sub_nonneg.mpr hk)]
    ring
  · rw [second_position u ht.1 d.thickness.le le_rfl,
      ramp_on (sub_le_self d.L (mul_nonneg hr.le ht.1)),surfaceVelocity,contactVelocity]
    linear_combination hl - t * hf - t * hm

end Kasumi.Transmission
end
#print axioms Kasumi.Transmission.positions_meet
#print axioms Kasumi.Transmission.injective_before
#print axioms Kasumi.Transmission.injective_after
#print axioms Kasumi.Transmission.ramp_on
#print axioms Kasumi.Transmission.ramp_off
#print axioms Kasumi.Transmission.first_position
#print axioms Kasumi.Transmission.second_position
#print axioms Kasumi.Transmission.contact_paths
