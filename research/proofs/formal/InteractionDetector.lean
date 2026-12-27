import InteractionLocalSensor

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

open Filter Topology
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ) (k : Index T)
    (c r : ℝ) (d : Wall) (t : ℝ) (u : Cross)

variable (hr : r^2=1) (ht : t ∈ times a)
include hr ht

theorem core_reading (hx : x ∈ Ioo 0 (core a (T.points.get k) t)) :
    rawSensor P T ξ (point P (site ξ k.val) r t u x) =
      readings P.D P.B u.2 P.α (middle (ok T k) P.α r) t (r*x) := by
  let h := ok T k
  obtain ⟨_,h₂,h₃,h₄⟩ := Buried.partition h ht
  have hh : 0 ≤ r*(r*x) := by rw [←mul_assoc,←sq,hr,one_mul]; exact hx.1.le
  have hv : x ∈ Ioo (0:ℝ) 2 := ⟨hx.1,(((hx.2.trans h₂).trans h₃).trans h₄)⟩
  have he := rear_local h ht P.α r hr (r*x)
  rw [point_reading P T ξ k r t u hr hv _ he]
  · have hm := middle_local h ht P.α r hr (r*x) hh
    have hg : readings P.D P.B u.2 P.α (rear h P.α r) t (r*x) =
        readings P.D P.B u.2 P.α (middle h P.α r) t (r*x) := by
      rw [readings_form _ _ _ _ he,readings_form _ _ _ _ hm]
      simp only [rear,middle,lift,(wake_same h ht hh).1,(wake_same h ht hh).2]
    exact hg
  filter_upwards [
    neighborhood_left P _ r (BuriedWeak.shock a (T.points.get k)) t u hr hx.2,
    neighborhood_left P _ r (contact a (T.points.get k)) t u hr (hx.2.trans h₂),
    neighborhood_left P _ r movingEdge t u hr ((hx.2.trans h₂).trans h₃)] with e hc hm ho
  simp only [movingEdge,contact,BuriedWeak.shock] at hc hm ho
  rw [active,if_pos ho.le,if_pos hm.le,if_pos hc.le]

theorem core_detector (ha : P.α ≠ 0) (hx : x ∈ Ioo 0 (core a (T.points.get k) t)) :
    detector P T ξ (point P (site ξ k.val) r t u x) =
      (share (compressed (T.points.get k)),residual (compressed (T.points.get k))) := by
  rw [detector,core_reading P T ξ k r t u hr ht hx]
  exact core_flat (ok T k) ht P.D P.B u.2 P.α r hr ha x ⟨hx.1.le,hx.2.le⟩

omit hr ht in
theorem zero_detector {w : Fan.Field} {D B z α : ℝ} (l : Fan.Local w t x) (he : w.ax t x = 0) :
    channels (readings D B z α w t x) = 0 := by
  rw [readings_form _ _ _ _ l]
  simp [channels,he,quiet_selector (by norm_num : |(0:ℝ)| ≤ 1/2)]

theorem fore_reading (hx : x ∈ Ioo (core a (T.points.get k) t) (meet a (T.points.get k) t)) :
    rawSensor P T ξ (point P (site ξ k.val) r t u x) =
      readings P.D P.B u.2 P.α (fore (ok T k) P.α r) t (r*x) := by
  obtain ⟨h₁,_,h₃,h₄⟩ := Buried.partition (ok T k) ht
  have hv : x ∈ Ioo (0:ℝ) 2 := ⟨h₁.trans hx.1,(hx.2.trans h₃).trans h₄⟩
  have he := fore_local (ok T k) ht P.α r hr (r*x)
  exact point_reading P T ξ k r t u hr hv (by
    filter_upwards [
      neighborhood_right P _ r (BuriedWeak.shock a (T.points.get k)) t u hr hx.1,
      neighborhood_left P _ r (contact a (T.points.get k)) t u hr hx.2,
      neighborhood_left P _ r movingEdge t u hr (hx.2.trans h₃)] with e hc hm ho
    simp only [movingEdge,contact,BuriedWeak.shock] at hc hm ho
    rw [active,if_pos ho.le,if_pos hm.le,if_neg (not_le.mpr hc)]) he

theorem fore_detector (hx : x ∈ Ioo (core a (T.points.get k) t) (meet a (T.points.get k) t)) :
    detector P T ξ (point P (site ξ k.val) r t u x) = 0 := by
  rw [detector,fore_reading P T ξ k r t u hr ht hx]
  exact zero_detector t (fore_local (ok T k) ht P.α r hr (r*x)) (by simp [fore,frozen,lift])

theorem mid_reading (hx : x ∈ Ioo (meet a (T.points.get k) t) (outer t)) :
    rawSensor P T ξ (point P (site ξ k.val) r t u x) =
      readings P.D P.B u.2 P.α (mid a (T.points.get k) P.α r) t (r*x) := by
  obtain ⟨h₁,h₂,_,h₄⟩ := Buried.partition (ok T k) ht
  have hv : x ∈ Ioo (0:ℝ) 2 := ⟨(h₁.trans h₂).trans hx.1,hx.2.trans h₄⟩
  have he := mid_local (ok T k) ht P.α r hr (r*x)
  exact point_reading P T ξ k r t u hr hv (by
    filter_upwards [
      neighborhood_right P _ r (contact a (T.points.get k)) t u hr hx.1,
      neighborhood_left P _ r movingEdge t u hr hx.2] with e hm ho
    simp only [movingEdge,contact] at hm ho
    rw [active,if_pos ho.le,if_neg (not_le.mpr hm)]) he

theorem mid_detector (hx : x ∈ Ioo (meet a (T.points.get k) t) (outer t)) :
    detector P T ξ (point P (site ξ k.val) r t u x) = 0 := by
  rw [detector,mid_reading P T ξ k r t u hr ht hx]
  exact zero_detector t (mid_local (ok T k) ht P.α r hr (r*x)) (by simp [mid,frozen,lift])

theorem far_reading (hx : x ∈ Ioo (outer t) 2) :
    rawSensor P T ξ (point P (site ξ k.val) r t u x) =
      readings P.D P.B u.2 P.α (outerLayer r) t (r*x) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := Buried.partition (ok T k) ht
  have hv : x ∈ Ioo (0:ℝ) 2 := ⟨((h₁.trans h₂).trans h₃).trans hx.1,hx.2⟩
  have he := outer_local ht r hr (r*x)
  exact point_reading P T ξ k r t u hr hv (by
    filter_upwards [neighborhood_right P _ r movingEdge t u hr hx.1] with e ho
    simp only [movingEdge] at ho
    rw [active,if_neg (not_le.mpr ho)]) he

theorem far_detector (hx : x ∈ Ioo (outer t) 2) :
    detector P T ξ (point P (site ξ k.val) r t u x) = 0 := by
  rw [detector,far_reading P T ξ k r t u hr ht hx]
  exact zero_detector t (outer_local ht r hr (r*x)) (by simp [outerLayer,lift])

end Kasumi.Interaction
#print axioms Kasumi.Interaction.core_reading
#print axioms Kasumi.Interaction.core_detector
#print axioms Kasumi.Interaction.zero_detector
#print axioms Kasumi.Interaction.fore_reading
#print axioms Kasumi.Interaction.fore_detector
#print axioms Kasumi.Interaction.mid_reading
#print axioms Kasumi.Interaction.mid_detector
#print axioms Kasumi.Interaction.far_reading
#print axioms Kasumi.Interaction.far_detector
