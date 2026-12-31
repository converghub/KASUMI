import ImpactStiffVelocity

/-! Upper bound for the second transfer. A change in the incident rise
affects the incoming velocity, the post state, and the pressure change
relative to that state. Each term costs at most the same secant bound. -/
noncomputable section
namespace Kasumi.Impact.Echo

variable (R : Fluid) {x y q : ℝ}

theorem stiff_velocity_increment (hx : 0 ≤ x) (h : x ≤ y) :
    R.v y-R.v x ≤ (R.post y (hx.trans h)).c/R.A*(y-x) := by
  have hv := curve_increment R (le_refl 0) hx h
  have hs := sound_le R (le_refl 0) (hx.trans h)
  rw [R.at_zero.2.2.2] at hs hv
  rw [sub_zero,sub_zero,R.curve_compress (hx.trans h),R.curve_compress hx] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hs R.A_pos.le) (sub_nonneg.mpr h))

theorem stiff_offset_growth (hx : 0 ≤ x) (h : x ≤ y) (hy : 0 < y) (hq : 0 ≤ q)
    (hv : (R.post x hx).curve (q-x) ≤ R.v x) :
    (R.post x hx).curve (q-x)-(R.post y hy.le).curve (q-x) ≤
      (R.post y hy.le).c/R.A*(y-x) := by
  have ht := sub_nonneg.mpr h
  apply le_of_mul_le_mul_left _ hy
  rcases le_total x q with hp|hp
  · have hm := (R.load.strict.monotoneOn hx hy.le h)
    rw [R.load_v,R.load_v] at hm
    have hu := stiff_velocity_increment R (le_refl 0) hy.le
    rw [R.at_zero.1,sub_zero,sub_zero] at hu
    linarith only [stiff_compression_growth R hx h hp,
      mul_le_mul_of_nonneg_left (hv.trans (hm.trans hu)) ht]
  have hn := add_nonneg hq ht
  have hu := curve_increment R hy.le hn (show q+(y-x) ≤ y by linarith only [hp])
  rw [sub_self,Fluid.curve_zero,zero_sub,show q+(y-x)-y = q-x by ring] at hu
  have hm := hu.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hn)
    (div_pos (R.post y hy.le).c_pos R.A_pos).le)
  linarith only [stiff_expansion_growth R hx h hq hp,mul_le_mul_of_nonneg_left hm ht]

theorem stiff_velocity_gap (L : Load) (hx : 0 ≤ x) (h : x ≤ y) (hy : 0 < y) (hq : 0 ≤ q)
    (he : L.v q = R.v x - (R.post x hx).curve (q-x)) :
    -((R.post y hy.le).curve (q-y)+L.v q-R.v y) ≤
      3*((R.post y hy.le).c/R.A)*(y-x) := by
  have hv : (R.post x hx).curve (q-x) ≤ R.v x := sub_nonneg.mp (he ▸ L.nonneg hq)
  have hm := curve_increment R hy.le hq (le_add_of_nonneg_right (sub_nonneg.mpr h))
  rw [show q+(y-x)-y = q-x by ring] at hm
  linarith only [he,hm,stiff_velocity_increment R hx h,stiff_offset_growth R hx h hy hq hv]

variable {i j : Incident} {D : ℝ}

theorem stiff_upper_mono (L : Load) (hx : 0 ≤ x) (h : x ≤ y) : L.upper x ≤ L.upper y :=
  add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 2) L.slope)
    (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))

def stiffGain (R : Fluid) (L : Load) (D : ℝ) (hD : 0 ≤ D) :=
  6*L.Z (max D (L.upper (R.v D)))*((R.post D hD).c/R.A)

theorem stiff_gain_pos (L : Load) (hD : 0 ≤ D) : 0 < stiffGain R L D hD :=
  mul_pos (mul_pos (by norm_num) (L.Z_pos (hD.trans (le_max_left _ _))))
    (div_pos (R.post D hD).c_pos R.A_pos)

theorem stiff_transfer_ordered (L : Load) (ha : i.a = j.a) (h : i.d ≤ j.d) (hd : j.d ≤ D) :
    j.star L-i.star L ≤ stiffGain j.a L D (j.strong.le.trans hd) * (j.d-i.d) := by
  have hi := (i.star_pos L).le
  have hs : i.star L ≤ j.star L := by
    rcases h.eq_or_lt with e|e
    · exact ((transfer_iff L ha).mpr e).le
    exact (transfer_strict L ha e).le
  have he := i.speed L
  rw [Incident.v,Incident.post,ha] at he
  have hv : -(j.residual L (i.star L)) ≤
      3*(j.post.c/j.a.A)*(j.d-i.d) :=
    stiff_velocity_gap j.a L i.strong.le h j.strong hi he
  have hm := j.increment L hi hs
  rw [j.star_eq,zero_sub] at hm
  have ht := (sound_le j.a j.strong.le hd)
  have hu := j.a.load.strict.monotoneOn j.strong.le (j.strong.le.trans hd) hd
  rw [j.a.load_v,j.a.load_v] at hu
  have hc := L.Z_mono ((j.star_bound L).trans (max_le_max hd (stiff_upper_mono L j.pos.le hu)))
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ht j.a.A_pos.le) (by norm_num : (0:ℝ) ≤ 3)) (sub_nonneg.mpr h)
  refine ((L.secant hi hs).trans (mul_le_mul (mul_le_mul_of_nonneg_left hc zero_le_two)
    (hm.trans (hv.trans hw)) (sub_nonneg.mpr (L.strict.monotoneOn hi (hi.trans hs) hs))
    (mul_nonneg zero_le_two (Real.sqrt_nonneg _)))).trans_eq ?_
  unfold stiffGain
  ring

theorem stiff_transfer_forward (L : Load) (ha : i.a = j.a) (hi : i.d ≤ D) (hj : j.d ≤ D) :
    |i.star L-j.star L| ≤ stiffGain i.a L D (i.strong.le.trans hi) * |i.d-j.d| := by
  have hp := (stiff_gain_pos i.a L (i.strong.le.trans hi)).le
  rcases le_total (j.star L) (i.star L) with h|h
  · have hx : j.d ≤ i.d := le_of_not_gt (fun hn => not_le.mpr (transfer_strict L ha hn) h)
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (stiff_transfer_ordered L ha.symm hx hi).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) hp)
  have hx : i.d ≤ j.d := le_of_not_gt (fun hn => not_le.mpr (transfer_strict L ha.symm hn) h)
  have ht := stiff_transfer_ordered L ha hx hj
  rw [←ha] at ht
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm i.d]
  exact ht.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp)

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.stiff_velocity_increment
#print axioms Kasumi.Impact.Echo.stiff_offset_growth
#print axioms Kasumi.Impact.Echo.stiff_velocity_gap
#print axioms Kasumi.Impact.Echo.stiff_upper_mono
#print axioms Kasumi.Impact.Echo.stiff_gain_pos
#print axioms Kasumi.Impact.Echo.stiff_transfer_ordered
#print axioms Kasumi.Impact.Echo.stiff_transfer_forward
