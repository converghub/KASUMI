import ImpactPopulationIntegrable

/-! What the observer can evaluate. At marked fronts only the graph, mass and outlet internal energy are used. At other joints the stipulated fixed load is retained. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Calorimetry
open Coupled MeasureTheory Set Filter
open scoped Topology

open Kasumi.Impact.Envelope Kasumi.Impact.Envelope.Observation
open PhaseAffine Flow
open Rail.Stability (tagged encode smooth_encode)

variable {F G : Plane → ℝ} {S : Set Plane} {t : ℝ}
variable {x : X} {l r : Body} {g : Graph} {ν : Vec} {a b c h D : ℝ}

open Interface.Germ

def outlet (g : Graph) (x : X) (l r : Body) :=
  if 0 ≤ carrier g x l then r.e x else l.e x

theorem outlet_eq (hf : Frame g x ν D c) :
    outlet g x l r = outletEnergy l r x ν D := by
  simp only [outlet,carrier,area_normal hf,Interface.normal_mass,outletEnergy,
    mul_nonneg_iff_of_pos_left hf.area]

def kept (q : Rates) (m : Site) := if m.mass = 0 then q.shock else 0

def direct (g : Graph) (x : X) (l r : Body) (m : Site) (k : ℝ) (H : Plane → ℝ) :=
  k + m.mass * (outlet g x l r - H m.state)

variable {hf : Envelope.Stable F} {q : Rates} {m : Site}

theorem direct_eq (hm : Reading S hf g x l r q m) (H : Plane → ℝ) :
    direct g x l r m (kept q m) H = (move q (debit m (H-F))).shock := by
  obtain ⟨hn,hp⟩ := (read_physical hm).2
  rw [direct,debit,indicator_of_mem hp,abs_of_nonneg hn,Pi.sub_apply]
  cases hm with
  | fixed _ => simp [move,kept,inactive]
  | @solid ν D c h a b fr hh _ _ hs =>
    have h₁ := (positive_sample hf hh fr.area hs).1
    rw [kept,if_neg h₁.ne',outlet_eq fr,move,split,mixed_heat hs]
    simp only [physical,sample,tagged]
    ring

theorem direct_pos (hm : Reading S hf g x l r q m) :
    0 ≤ direct g x l r m (kept q m) (ceiling S F) ∧
    direct g x l r m (kept q m) (ceiling S F) ≤ q.shock := by
  rw [direct_eq hm]
  exact ⟨sub_nonneg.mpr (dominant hm).2,sub_le_self _ (dominant hm).1⟩

theorem kept_agrees (q : Rates) (m : Site) (H : Plane → ℝ) :
    kept (move q (debit m H)) m = kept q m := by
  by_cases hz : m.mass = 0 <;> simp [kept,hz,debit,move]

end Kasumi.Impact.Atlas.Calorimetry
#print axioms Kasumi.Impact.Atlas.Calorimetry.outlet_eq
#print axioms Kasumi.Impact.Atlas.Calorimetry.direct_eq
#print axioms Kasumi.Impact.Atlas.Calorimetry.direct_pos
#print axioms Kasumi.Impact.Atlas.Calorimetry.kept_agrees
