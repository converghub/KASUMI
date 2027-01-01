import release_gas
import release_solution

/-! The lighter gas is half a reference unit from the solid. The
stronger water shock arrives earlier and drives the surface faster. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set

def edge : ℝ := -0.5

def hit (b : Branch) := 0.5 / speed water 1 (contactP b)

def surfaceAt (b : Branch) (t : ℝ) := edge + surfaceU b * max (t-hit b) 0

theorem water_speed_sq {p : ℝ} (hp : 1 < p) :
    4*(speed water 1 p)^2 = p + 1/J water p := by
  obtain ⟨_,hm,hf⟩ := rankine_hugoniot water le_rfl hp
  rw [J_base] at hm
  obtain ⟨⟨hj,_⟩,he⟩ := stretch_spec water hp.le
  have hj' : J water p < 1 :=
    (J_falls water (le_refl (1:ℝ)) hp.le hp).trans_eq (J_base water)
  have e : 1/(J water p)^2 = p := by simpa [pressure,water] using he
  rw [show water.rho = 4 from rfl,← hm] at hf
  apply mul_right_cancel₀ (sub_pos.mpr hj').ne'
  calc
    _ = p - 1 := by linear_combination hf
    _ = _ := by
      have heq : p * J water p = 1 / J water p := by
        nth_rw 1 [← e]
        field_simp
        ring
      have hcancel := div_mul_cancel₀ (1:ℝ) hj.ne'
      linear_combination heq + hcancel

theorem arrival (b : Branch) : hit b ∈ Ioo 0.5 0.75 ∧ (back b).d * hit b = edge := by
  have h : 1 < contactP b ∧ contactP b < 1.3 := (post (bracket b)).2
  have hv := (rankine_hugoniot water le_rfl h.1).1
  obtain ⟨hl,_,hr⟩ := water_lax h.1 h.2
  have hc : 2/3 < cw 1 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  unfold hit
  refine ⟨⟨(lt_div_iff₀ hv).mpr ?_,(div_lt_iff₀ hv).mpr ?_⟩,?_⟩
  · linarith only [hr]
  · linarith only [hc,hl]
  · change -speed water 1 (contactP b) * _ = -0.5
    rw [neg_mul,mul_div_cancel₀ _ hv.ne']

theorem hit_rises : StrictMono hit := by
  intro a b h
  have ha : 1 < contactP a := (post (bracket a)).2.1
  have hb : 1 < contactP b := (post (bracket b)).2.1
  have hj := J_falls water hb.le ha.le (pressure_strict h)
  have hv := (rankine_hugoniot water le_rfl hb).1
  have hv' := (rankine_hugoniot water le_rfl ha).1
  apply div_lt_div_of_pos_left (by norm_num) hv
  have hs := add_lt_add (pressure_strict h)
    (one_div_lt_one_div_of_lt (stretch_spec water ha.le).1.1 hj)
  rw [← water_speed_sq ha,← water_speed_sq hb] at hs
  exact (abs_lt_of_sq_lt_sq' (by linarith only [hs]) hv'.le).2

theorem surface_rises {t : ℝ} (ht : 0.75 ≤ t) : StrictMono (fun b => surfaceAt b t) := by
  intro a b h
  have hb := ((arrival b).1.2.trans_le ht)
  have ha := (hit_rises h).trans hb
  dsimp only [surfaceAt]
  rw [max_eq_left (sub_pos.mpr ha).le,max_eq_left (sub_pos.mpr hb).le]
  apply add_lt_add_left
  exact (mul_lt_mul_of_pos_right (surface_strict h) (sub_pos.mpr ha)).trans
    (mul_lt_mul_of_neg_left (sub_lt_sub_left (hit_rises h) t) (surface_goes_left b))

theorem time_order (b : Branch) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (hit b)) :
    ordered t edge (pattern b edge) := by
  have pre := arrangement b (le_refl (-1:ℝ)) (t := t)
    ⟨ht.1,ht.2.trans ((arrival b).1.2.le.trans (by norm_num))⟩
  have hw : edge ≤ (back b).d*t :=
    (arrival b).2.symm.trans_le (mul_le_mul_of_nonpos_left ht.2 (wave_speeds b).2.1.le)
  have ea : point (surface edge) t = edge := by simp [surface,contact,point]
  have eb : point (back b) t = (back b).d*t := zero_add _
  simp only [pattern,ordered] at pre ⊢
  rw [ea]
  rw [eb] at pre ⊢
  exact ⟨le_rfl,hw,pre.2.2⟩

end Kasumi.Release
end
#print axioms Kasumi.Release.water_speed_sq
#print axioms Kasumi.Release.arrival
#print axioms Kasumi.Release.hit_rises
#print axioms Kasumi.Release.surface_rises
#print axioms Kasumi.Release.time_order
