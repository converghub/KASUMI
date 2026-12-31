import ImpactWindowSurvey

/-! The mixed second variation in the physical transverse direction and the thermal split have an exact Cartesian joint range within the calibrated twin family. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

open Reinforced (Accumulates Survey minimumResponse)
variable {r : Rig} {T : Set ℝ} {α : Type} {w ε : ℝ} {S : Material}
variable (plan : Dossier r T → Survey α)

def Allowed (r : Rig) (T : Set ℝ) (L : ℝ) :=
  minimumResponse r ≤ L ∧ (Accumulates T 0 → L = minimumResponse r)

theorem response_condition (L : ℝ) (hε : 0 < ε) :
    (∃ w S, Matches plan ε w S ∧ 2*w*r.d.k = L) ↔ Allowed r T L := by
  constructor
  · rintro ⟨w,S,h,rfl⟩
    refine ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.1.lower zero_le_two)
      r.d.stiffness.le,fun ht => ?_⟩
    rw [forced h ht]
    rfl
  rintro ⟨hl,hc⟩
  have hk := mul_pos zero_lt_two r.d.stiffness
  let w := L / (2*r.d.k)
  have hw : Reinforced.weight r ≤ w := by
    apply (le_div_iff₀ hk).mpr
    unfold minimumResponse at hl
    linarith only [hl]
  have hs : Accumulates T 0 → w = Reinforced.weight r := by
    intro h
    apply (div_eq_iff hk.ne').mpr
    rw [hc h,minimumResponse]
    ring
  obtain ⟨A,h⟩ := (matching plan hε).mpr ⟨hw,hs⟩
  refine ⟨w,A,h,?_⟩
  rw [mul_comm 2,mul_assoc]
  exact div_mul_cancel₀ _ hk.ne'

theorem joint (hε : 0 < ε) (ht : criticalSlip r ≤ r.d.V) (q L : ℝ) :
    (∃ w S, Matches plan ε w S ∧ Complete r S w ∧
      ∃ v : Models r, Stability.heat v = q ∧
        ∀ f c x, ∀ hx : x ∈ Rim.domain r c, 1 < x 2 → ∀ i,
          Reinforced.response r f c S x i = L ∧
          rankTest r S v (Reinforced.sideIndex r x) i x hx.1.2.2
            Reinforced.polarization Reinforced.direction 0 = L) ↔
      q ∈ Ioo 0 (cap r) ∧ Allowed r T L := by
  constructor
  · rintro ⟨w,S,h,_,v,rfl,hL⟩
    refine ⟨heat_mem v,(response_condition plan L hε).mp ⟨w,S,h,?_⟩⟩
    let f : Profile := ⟨fun _ => 1,contDiff_const,fun _ => one_pos⟩
    let c : Rim.Arc := ⟨1,1,one_pos,one_pos⟩
    have hx := Reinforced.station_domain r c
    have hy := Reinforced.station_solid r
    exact (Reinforced.response_eq h.1 f c hx hy true).symm.trans (hL f c _ hx hy true).1
  rintro ⟨hq,hl⟩
  obtain ⟨w,S,h,he⟩ := (response_condition plan L hε).mpr hl
  obtain ⟨v,hv⟩ := (exact_choice (positive_solid r) q).mpr hq
  exact ⟨w,S,h,complete (from_twin h.1) ht,v,hv,fun f c _ hx hy i =>
    ⟨(Reinforced.response_eq h.1 f c hx hy i).trans he,
      (stiffness (from_twin h.1) hx.1 hy.le v _ i).trans he⟩⟩

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.response_condition
#print axioms Kasumi.Impact.Atlas.Rail.Window.joint
