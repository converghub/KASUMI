import ImpactMatch
import ImpactRow

/-! A reflected wave with three branches for all load orderings.
The middle region degenerates to a line when no fan is present. -/
noncomputable section
namespace Kasumi.Impact.Incident
open Coupled Wedge

variable (i : Incident) (b : Load) (f : ℝ → ℝ) (x t : ℝ)
variable {a e : ℝ} {l r : Line}

def middle : Body :=
  if i.delta b < 0 then Fan.Shear.body i.post i.v f x t else i.before f x t

def packet (l r : Line) : Row :=
  let L := path x t (i.rear b)
  let R := path x t (i.tip b)
  ((Row.cell l L (i.before f x t)).join (Row.cell L R (i.middle b f x t)) 0 0).join
    (Row.cell R r (i.after b f x t)) (i.reflectWork b) (i.reflectHeat b)

theorem packet_middle (hf : ContDiff ℝ 2 f) (ha : t ≤ a) :
    Panel a e (path x t (i.rear b)) (path x t (i.tip b)) (i.middle b f x t) := by
  by_cases h : i.delta b < 0
  · rw [middle,if_pos h,tip,if_pos h,i.rear_fan b h]
    exact Fan.panel i.post i.v f x t hf (i.range b) h ha
  rw [middle,if_neg h,tip,if_neg h]
  exact (i.before_smooth f x t hf).panel (fun _ _ => le_rfl)

theorem packet_head (ha : t ≤ a) :
    OnFace a (path x t (i.rear b)) (i.before f x t) (i.middle b f x t) 0 0 := by
  intro z ht hz
  by_cases h : i.delta b < 0
  · rw [middle,if_pos h]
    rw [i.rear_fan b h] at hz
    exact carry (Fan.meet_head i.post i.v f x t (ha.trans_lt ht) hz)
  rw [middle,if_neg h]
  exact flat _ _ _

theorem packet_tail (ha : t ≤ a) :
    OnFace a (path x t (i.tip b)) (i.middle b f x t) (i.after b f x t)
      (i.reflectWork b) (i.reflectHeat b) := by
  intro z ht hz
  by_cases h : i.delta b < 0
  · rw [tip,if_pos h] at hz
    rw [middle,if_pos h,after,speed_fan i b h.le,out,dif_pos h,
      (i.no_source b h.le).1,(i.no_source b h.le).2]
    exact carry (Fan.meet_tail i.post i.v f x t (i.range b) (ha.trans_lt ht) hz)
  rw [tip,if_neg h] at hz
  rw [middle,if_neg h,tip,if_neg h]
  exact (i.backwards b f x t (le_of_not_gt h) hz).1

theorem packet_valid (hf : ContDiff ℝ 2 f) (ha : t ≤ a)
    (hl : Ordered a e l (path x t (i.rear b))) (hr : Ordered a e (path x t (i.tip b)) r) :
    (i.packet b f x t l r).valid a e :=
  ⟨⟨(i.before_smooth f x t hf).panel hl,i.packet_middle b f x t hf ha,rfl,
     i.packet_head b f x t ha⟩,(i.after_smooth b f x t hf).panel hr,rfl,
     i.packet_tail b f x t ha⟩

theorem packet_start (l r : Line) (j : Channel) (φ : Scalar) :
    (i.packet b f x t l r).sectionAt j φ t =
      slice t (Wedge.pos l t) x (test φ (j.flow (i.before f x t))) +
      slice t x (Wedge.pos r t) (test φ (j.flow (i.after b f x t))) := by
  simp [packet,Row.sectionAt,Row.volume,path_pos,slice_zero]

theorem packet_congr {l' r' : Line} (j : Channel) (φ : Scalar) (s : ℝ)
    (hl : Wedge.pos l s = Wedge.pos l' s) (hr : Wedge.pos r s = Wedge.pos r' s) :
    (i.packet b f x t l r).sectionAt j φ s =
      (i.packet b f x t l' r').sectionAt j φ s := by
  simp only [packet,Row.sectionAt,Row.volume,hl,hr]

theorem packet_heat (l r : Line) (φ : Scalar) (a e : ℝ) :
    (i.packet b f x t l r).heat a e φ =
      span a e (path x t (i.tip b)) φ * i.reflectHeat b := by
  simp [packet,Row.heat,Row.surfaces,Row.east]

end Kasumi.Impact.Incident
#print axioms Kasumi.Impact.Incident.packet_middle
#print axioms Kasumi.Impact.Incident.packet_head
#print axioms Kasumi.Impact.Incident.packet_tail
#print axioms Kasumi.Impact.Incident.packet_valid
#print axioms Kasumi.Impact.Incident.packet_start
#print axioms Kasumi.Impact.Incident.packet_congr
#print axioms Kasumi.Impact.Incident.packet_heat
