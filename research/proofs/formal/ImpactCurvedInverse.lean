import ImpactCurvedObserve

/-! Full thermal data recover the discontinuous image on both sides,
including its one-sided values on the null curve of intersection. Thus
the location of a genuine slip is determined even if neither of the two
smooth incident profiles nor the gas parameters are supplied. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine
open scoped Topology

variable (H : Sheet) (f g : Profile) (p : Params)

def minus (y z : ℝ) := coeff p * (if y ≤ H.h z then f.u y else g.u y)
def plus (y z : ℝ) := coeff p * (if y < H.h z then f.u y else g.u y)

theorem image_cont {a : Vec} (ha : a 1 ≠ H.h (a 2)) :
    ContinuousAt (thermalImage H f g p) a := by
  apply continuousAt_const.mul
  have h : Continuous (fun b : Vec => H.h (b 2)) :=
    H.smooth.continuous.comp (continuous_apply _)
  rcases lt_or_gt_of_ne ha with hl|hr
  · apply (f.smooth.continuous.comp (continuous_apply (1 : Axis))).continuousAt.congr
    filter_upwards [(isOpen_lt (continuous_apply 1) h).mem_nhds hl] with b hb
    exact (if_pos (show b 1 < H.h (b 2) from hb).le).symm
  apply (g.smooth.continuous.comp (continuous_apply (1 : Axis))).continuousAt.congr
  filter_upwards [(isOpen_lt h (continuous_apply 1)).mem_nhds hr] with b hb
  exact (if_neg (not_le.mpr (show H.h (b 2) < b 1 from hb))).symm

theorem left_limit (y z : ℝ) :
    Tendsto (fun r => thermalImage H f g p ![0,r,z]) (𝓝[<] y) (𝓝 (minus H f g p y z)) := by
  unfold minus
  split
  · rename_i h
    refine ((continuous_const.mul f.smooth.continuous).continuousWithinAt).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact congrArg (coeff p * ·) (if_pos ((show r < y from hr).le.trans h)).symm
  rename_i h
  refine ((continuous_const.mul g.smooth.continuous).continuousWithinAt).tendsto.congr' ?_
  filter_upwards [(eventually_gt_nhds (lt_of_not_ge h)).filter_mono nhdsWithin_le_nhds] with r hr
  exact congrArg (coeff p * ·) (if_neg (not_le.mpr hr)).symm

theorem right_limit (y z : ℝ) :
    Tendsto (fun r => thermalImage H f g p ![0,r,z]) (𝓝[>] y) (𝓝 (plus H f g p y z)) := by
  unfold plus
  split
  · rename_i h
    refine ((continuous_const.mul f.smooth.continuous).continuousWithinAt).tendsto.congr' ?_
    filter_upwards [(eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds] with r hr
    exact congrArg (coeff p * ·) (if_pos hr.le).symm
  rename_i h
  refine ((continuous_const.mul g.smooth.continuous).continuousWithinAt).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact congrArg (coeff p * ·)
    (if_neg (not_le.mpr ((le_of_not_gt h).trans_lt (show y < r from hr)))).symm

theorem contrast_iff (y z : ℝ) :
    minus H f g p y z ≠ plus H f g p y z ↔ y = H.h z ∧ f.u y ≠ g.u y := by
  unfold minus plus
  rcases lt_trichotomy y (H.h z) with h|h|h
  · simp [h,h.le,h.ne]
  · simp [h,mul_right_inj' (coeff_pos p).ne']
  simp [not_lt.mpr h.le,not_le.mpr h,h.ne']

variable {H f g p} {K : Sheet} {u v : Profile} {q : Params} {D E : ℝ}

theorem image_equal (h : SameData (mesh H f g p D) (mesh K u v q E))
    {y z : ℝ} (hl : y ≠ H.h z) (hr : y ≠ K.h z) :
    thermalImage H f g p ![0,y,z] = thermalImage K u v q ![0,y,z] := by
  let U := {a : Vec | a 1 ≠ H.h (a 2)} ∩ {a : Vec | a 1 ≠ K.h (a 2)}
  have ho : IsOpen U :=
    (isOpen_ne_fun (continuous_apply _) (H.smooth.continuous.comp (continuous_apply _))).inter
      (isOpen_ne_fun (continuous_apply _) (K.smooth.continuous.comp (continuous_apply _)))
  apply Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae (data_iff.mp h).2) ho
    (fun _ ha => (image_cont H f g p ha.1).continuousWithinAt)
    (fun _ ha => (image_cont K u v q ha.2).continuousWithinAt)
  exact ⟨hl,hr⟩

theorem traces_equal (h : SameData (mesh H f g p D) (mesh K u v q E)) (y z : ℝ) :
    minus H f g p y z = minus K u v q y z ∧ plus H f g p y z = plus K u v q y z := by
  have avoid (b : ℝ) : ∀ᶠ r in 𝓝[≠] y, r ≠ b := by
    by_cases e : y = b
    · subst b
      exact self_mem_nhdsWithin
    exact nhdsWithin_le_nhds ((isOpen_ne_fun continuous_id (continuous_const (y := b))).mem_nhds e)
  have he : (fun r => thermalImage H f g p ![0,r,z]) =ᶠ[𝓝[≠] y]
      (fun r => thermalImage K u v q ![0,r,z]) := by
    filter_upwards [avoid (H.h z),avoid (K.h z)] with r hr hs
    exact image_equal h hr hs
  exact ⟨tendsto_nhds_unique_of_eventuallyEq (left_limit H f g p y z)
    (left_limit K u v q y z) (he.filter_mono (nhdsLT_le_nhdsNE y)),
    tendsto_nhds_unique_of_eventuallyEq (right_limit H f g p y z)
    (right_limit K u v q y z) (he.filter_mono (nhdsGT_le_nhdsNE y))⟩

theorem recover_sheet (h : SameData (mesh H f g p D) (mesh K u v q E))
    (z : ℝ) (hc : f.u (H.h z) ≠ g.u (H.h z)) :
    H.h z = K.h z ∧ coeff p * f.u (H.h z) = coeff q * u.u (K.h z) ∧
      coeff p * g.u (H.h z) = coeff q * v.u (K.h z) := by
  obtain ⟨hl,hr⟩ := traces_equal h (H.h z) z
  have hj := (contrast_iff H f g p (H.h z) z).mpr ⟨rfl,hc⟩
  rw [hl,hr] at hj
  have he := ((contrast_iff K u v q (H.h z) z).mp hj).1
  refine ⟨he,?_,?_⟩
  · simpa [minus,he] using hl
  simpa [plus,he] using hr

theorem recover_shape (h : SameData (mesh H f g p D) (mesh K u v q E))
    (hc : ∀ z, f.u (H.h z) ≠ g.u (H.h z)) : H.h = K.h :=
  funext fun z => (recover_sheet h z (hc z)).1

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.image_cont
#print axioms Kasumi.Impact.Atlas.Curved.left_limit
#print axioms Kasumi.Impact.Atlas.Curved.right_limit
#print axioms Kasumi.Impact.Atlas.Curved.contrast_iff
#print axioms Kasumi.Impact.Atlas.Curved.image_equal
#print axioms Kasumi.Impact.Atlas.Curved.traces_equal
#print axioms Kasumi.Impact.Atlas.Curved.recover_sheet
#print axioms Kasumi.Impact.Atlas.Curved.recover_shape
