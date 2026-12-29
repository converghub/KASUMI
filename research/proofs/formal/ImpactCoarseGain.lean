import ImpactCoarseFocus

/-! A positive signed bias on one and the same finite mesh at both
endpoints. Freeze a cell containing the terminal plate front. This
front has no physical shock production. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory Finset

def unitBase : Base :=
  ⟨0,1,0,1,le_rfl,zero_le_one,le_rfl,le_rfl,zero_le_one,le_rfl⟩

theorem unit_box (l r : ℝ) : box unitBase l r = slab l r := by
  rw [box_set]
  rfl

theorem unit_area : area unitBase = 1 := by norm_num [area,height,unitBase]

theorem unit_height : height unitBase = 1 := by norm_num [height,unitBase]

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

theorem plate_order (h : S.Oriented) :
    S.depth < solidEdge S w.finish ∧ solidEdge S w.finish < solidTip S w.finish := by
  exact ⟨lt_add_of_pos_right _ (mul_pos S.speed_pos (sub_pos.mpr w.late)),
    add_lt_add_left (mul_lt_mul_of_pos_right h (sub_pos.mpr w.late)) _⟩

theorem resting_plate {l : ℝ} (hl : S.depth ≤ l) :
    Trace (stateAt d w b i w.start) (slab l w.right) S.solid.ρ 0 d.rate (solidOffset d b) := by
  filter_upwards [slab_ae l w.right] with p hp
  have hx := hl.trans_lt hp.1
  have hf : Solution.field d w b i (embed w.start p) = plate d S.solid 0 b := by
    rw [row_field,row,if_pos (w.early.trans S.time_pos).le,if_pos w.early.le]
    simp only [waiting,sheet,initialGas,support,Row.atPoint,Row.east,still_pos,
      show embed w.start p 1 = p 0 from rfl,if_neg (not_le.mpr hx),
      if_neg (not_le.mpr (S.deep.trans hx))]
  simp only [stateAt,snapshot,hf]
  refine ⟨?_,rfl,rfl,?_⟩
  · change S.solid.ρ / Solid.stretchRatio S.solid 0 = _
    simp [Solid.stretchRatio]
  change d.rate * y b (embed w.start p) = _
  simp [y,embed,solidOffset,mul_add]

theorem start_plate_bias (h : S.Oriented) :
    let l := solidEdge S w.finish
    hidden (stateAt d w b i w.start) (slab l w.right) =
      S.solid.ρ * (w.right-l) * d.rate^2 / 24 := by
  intro l
  obtain ⟨hl,hx⟩ := plate_order w h
  have hm := actual_moments d w b i h ⟨le_rfl,(ordered_time w).le⟩
  have hs : w.left ≤ l := w.left_neg.le.trans (S.deep.trans hl).le
  have ht := resting_plate d w b i hl.le
  have he := moments_mono hm (slab_mono hs (le_refl w.right))
  rw [collapse_axis he (ht.mono fun _ k => k.2.1) (ht.mono fun _ k => k.2.2.1)]
  have hw : l < w.right := hx.trans_le w.final
  have hp := box_trace unitBase hw (by rw [unit_area]; exact zero_lt_one)
    S.solid.density (by rw [unit_box]; exact he)
    (show Trace (stateAt d w b i w.start) (box unitBase l w.right) S.solid.ρ
      0 d.rate (solidOffset d b) by rw [unit_box]; exact ht)
  rw [unit_box,unit_height,unit_area,mul_one,mul_one] at hp
  rw [hp.2.2.2.2,hp.1]

theorem end_plate_bias (h : S.Oriented) (hr : solidTip S w.finish < w.right) :
    let l := solidEdge S w.finish
    let x := solidTip S w.finish
    hidden (stateAt d w b i w.finish) (slab l w.right) =
      jumpCost (plateFront S h) (x-l) (w.right-x) + steelMass w * d.rate^2 / 24 := by
  intro l x
  have hc := plate_layer d w b i h w.late le_rfl
  have he := shear_rectangle unitBase hc le_rfl (plate_order w h).2 hr le_rfl
    (by rw [unit_area]; exact zero_lt_one)
  have hm : cutMass (plateFront S h) (x-l) (w.right-x) = steelMass w := by
    have h₀ := plate_balance w h w.finish
    simp only [width,aligned,path_pos,still_pos] at h₀
    exact h₀
  rw [unit_box,conservative_identity hc.moments,unit_area,unit_height,mul_one,one_mul] at he
  exact he.trans (by rw [hm])

theorem plate_gain (h : S.Oriented) (hr : solidTip S w.finish < w.right) :
    let l := solidEdge S w.finish
    hidden (stateAt d w b i w.start) (slab l w.right) <
      hidden (stateAt d w b i w.finish) (slab l w.right) := by
  intro l
  rw [start_plate_bias d w b i h,end_plate_bias d w b i h hr]
  have hj := jump_nonneg (plateFront S h) (sub_nonneg.mpr (plate_order w h).2.le)
    (sub_nonneg.mpr hr.le)
  have hp : S.solid.ρ * (w.right-l) < steelMass w :=
    mul_lt_mul_of_pos_left (sub_lt_sub_left (plate_order w h).1 _) S.solid.density
  exact (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hp (sq_pos_of_pos d.strain))
    (by norm_num : (0:ℝ) < 24)).trans_le (le_add_of_nonneg_left hj)

theorem positive_mesh (h : S.Oriented) (hr : solidTip S w.finish < w.right) :
    ∃ v ∈ attainable d w, 0 < v := by
  have hs := w.left_neg.le.trans (S.deep.trans (plate_order w h).1).le
  have hp : 0 < localShift d w (slab (solidEdge S w.finish) w.right) :=
    sub_pos.mpr (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => plate_gain d w i.1 i.2 h hr))
  obtain ⟨v,hv,hm⟩ := mem_closure_iff.mp (local_attainable d w h hs le_rfl)
    (Set.Ioi 0) isOpen_Ioi hp
  exact ⟨v,hm,hv⟩

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.unit_box
#print axioms Kasumi.Impact.Coarse.unit_area
#print axioms Kasumi.Impact.Coarse.unit_height
#print axioms Kasumi.Impact.Coarse.plate_order
#print axioms Kasumi.Impact.Coarse.resting_plate
#print axioms Kasumi.Impact.Coarse.start_plate_bias
#print axioms Kasumi.Impact.Coarse.end_plate_bias
#print axioms Kasumi.Impact.Coarse.plate_gain
#print axioms Kasumi.Impact.Coarse.positive_mesh
