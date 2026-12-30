import ImpactMarginal

/-! Exact closed forms of all four nonsingular-in-x contributions. All
integrals include the two constituents and both strips. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S)

def elapsed := w.finish - w.start
def dragTotal := 4 * waterMass S * ((drift d w.start ^ 2 - drift d w.finish ^ 2)/2)
def liquidTotal := 4 * waterMass S * elapsed w * fluidRate d
def solidTotal := 4 * steelMass w * elapsed w * solidRate d
def slipTotal := 4 * waterMass S * elapsed w * jointRate d

theorem ordered_time : w.start < w.finish := w.early.trans (S.time_pos.trans w.late)
theorem elapsed_pos : 0 < elapsed w := sub_pos.mpr (ordered_time w)

theorem drag_total (h : S.Oriented) (hn : Nonexpanding S) :
    timeline w (fun a e => dragLoss d a e ones) = dragTotal d w := by
  have hc : Continuous (fun t => drift d t ^ 2) := by unfold drift; fun_prop
  have hm := water_integral w d h hn hc
  rw [drift_integral] at hm
  simp only [timeline,dragLoss,both,ones,Pi.one_apply,one_mul,dragTotal] at hm ⊢
  linear_combination 4 * hm

theorem time_integral : (∫ _t in w.start..w.finish, (1:ℝ)) = elapsed w := by
  simp [elapsed]

theorem liquid_total (h : S.Oriented) (hn : Nonexpanding S) :
    timeline w (fun a e => liquidLoss d a e ones) = liquidTotal d w := by
  have hm := water_integral w d h hn (f := fun _ => 1) continuous_const
  rw [time_integral] at hm
  simp only [timeline,liquidLoss,both,ones,liquidTotal] at hm ⊢
  linear_combination 4 * fluidRate d * hm

theorem solid_total (h : S.Oriented) (hn : Nonexpanding S) :
    timeline w (fun a e => solidLoss d a e ones) = solidTotal d w := by
  have hm := steel_integral w d h hn (f := fun _ => 1) continuous_const
  rw [time_integral] at hm
  simp only [timeline,solidLoss,both,ones,solidTotal] at hm ⊢
  linear_combination 4 * solidRate d * hm

theorem slip_total (hn : Nonexpanding S) :
    timeline w (fun a e => slipLoss d a e ones) = slipTotal d w := by
  have hm := water_duration w hn (f := 1) continuous_const
  have hi : (∫ t in w.start..w.finish, (1 : ℝ → ℝ) t) = elapsed w := time_integral w
  rw [hi] at hm
  have hs {a e : ℝ} (h : a ≤ e) : seamArea a e ones = duration a e 1 :=
    funext fun l => funext (joint_time h l)
  simp only [timeline,slipLoss,hs w.early.le,hs S.time_pos.le,hs w.late.le,slipTotal] at hm ⊢
  linear_combination 4 * jointRate d * hm

theorem totals_pos :
    0 < dragTotal d w ∧ 0 < liquidTotal d w ∧ 0 < solidTotal d w ∧ 0 < slipTotal d w := by
  have hf := mul_pos (by norm_num : (0:ℝ)<4) (water_mass_pos S)
  have hs := mul_pos (by norm_num : (0:ℝ)<4) (steel_mass_pos w)
  have ht := elapsed_pos w
  rw [dragTotal,←drift_integral]
  exact ⟨mul_pos hf (drift_integral_pos d (ordered_time w)),
    mul_pos (mul_pos hf ht) (fluid_pos d),mul_pos (mul_pos hs ht) (solid_pos d),
    mul_pos (mul_pos hf ht) (joint_pos d)⟩

theorem partition_ratio : slipTotal d w / liquidTotal d w = d.V / d.α := by
  have m := water_mass_pos S
  have t := elapsed_pos w
  have v := d.viscosity
  have s := d.shear
  rw [slipTotal,liquidTotal,jointRate,fluidRate]
  field_simp
  ring

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.ordered_time
#print axioms Kasumi.Impact.Film.elapsed_pos
#print axioms Kasumi.Impact.Film.drag_total
#print axioms Kasumi.Impact.Film.time_integral
#print axioms Kasumi.Impact.Film.liquid_total
#print axioms Kasumi.Impact.Film.solid_total
#print axioms Kasumi.Impact.Film.slip_total
#print axioms Kasumi.Impact.Film.totals_pos
#print axioms Kasumi.Impact.Film.partition_ratio
