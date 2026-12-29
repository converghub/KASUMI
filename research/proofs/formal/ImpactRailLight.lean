import ImpactRailArea

/-! A measurement can be arbitrarily small, nonsmooth or made by a
control volume. Positivity on one neighbourhood of the junction suffices. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine
open Crossing (Profile Params Side up down)
open Curved (shock)

variable (r : Rig) (f : Profile) (b i j : Bool) (x : X)

def junction (t z : ℝ) : X := ![t,r.D*t,1,z]

structure Sees (φ : Scalar) : Prop where
  bounded : Nice φ
  compact : HasCompactSupport φ
  physical : Function.support φ ⊆ domain r.d
  nonneg : 0 ≤ φ
  positive : ∃ t z, ∀ᶠ y in 𝓝 (junction r t z), 0 < φ y

variable {r} {φ : Scalar}

theorem nearby {Y : Type} [TopologicalSpace Y] {P Q : Y → Prop} {p : Y}
    (hp : ∀ᶠ y in 𝓝 p, P y) (g : ℝ → Y)
    (hc : Continuous g) (hz : g 0 = p) (hq : ∀ t : ℝ, 0 < t → Q (g t)) :
    ∃ y, (∀ᶠ z in 𝓝 y, P z) ∧ Q y := by
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ z in 𝓝 (g t), P z := by
    have ht : Tendsto g (𝓝[>] 0) (𝓝 p) := hz ▸ hc.continuousWithinAt
    exact ht.eventually (eventually_eventually_nhds.mpr hp)
  obtain ⟨t,ha,hb⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨g t,ha,hq t hb⟩

theorem along_shock (h : Sees r φ) :
    ∃ y, ∀ᶠ z in 𝓝 y, 0 < φ (face (shock r.D) z) := by
  obtain ⟨t,z,ht⟩ := h.positive
  refine ⟨![t,1,z],?_⟩
  rw [show junction r t z = face (shock r.D) ![t,1,z] by
    simp [Curved.shock_face,junction]] at ht
  exact (face_cont _).continuousAt.eventually ht

theorem along_seam (h : Sees r φ) :
    ∃ y, ∀ᶠ z in 𝓝 y, 0 < cutTrace r false φ (face (plane 1) z) := by
  obtain ⟨t,z,ht⟩ := h.positive
  have hw (y : Vec) : face (plane 1) y = ![y 0,y 1,1,y 2] := Curved.wall_face _ _
  have hc : ∀ᶠ w in 𝓝 (![t,r.D*t,z] : Vec), 0 < φ (face (plane 1) w) := by
    rw [show junction r t z = face (plane 1) ![t,r.D*t,z] by simp [hw,junction]] at ht
    exact (face_cont _).continuousAt.eventually ht
  obtain ⟨y,ha,hb⟩ := nearby (Q := fun w => face (plane 1) w ∈ side (shock r.D) (-1))
    hc (fun s => ![t,r.D*t-s,z])
    (by apply continuous_pi; intro l; fin_cases l <;> simp <;> fun_prop)
    (by simp) (by intro s hs; simp [side,Curved.shock_level,hw,hs])
  refine ⟨y,?_⟩
  filter_upwards [ha,(face_cont (plane 1)).continuousAt.eventually
      ((side_open _ _).eventually_mem hb)] with w he hy
  exact he.trans_eq (indicator_of_mem hy φ).symm

theorem along_layer (h : Sees r φ) (l : Bool) :
    ∃ y, ∀ᶠ z in 𝓝 y, 0 < φ z ∧ 0 < z 2 ∧ (if l then 1 < z 2 else z 2 < 1) := by
  obtain ⟨t,z,ht⟩ := h.positive
  have hw := ht.and ((continuous_apply (2 : Slot)).continuousAt.eventually
    (eventually_gt_nhds (show 0 < junction r t z 2 from one_pos)))
  have ho : IsOpen {w : X | if l then 1 < w 2 else w 2 < 1} := by
    cases l
    · exact isOpen_lt (continuous_apply _) continuous_const
    exact isOpen_lt continuous_const (continuous_apply _)
  obtain ⟨y,ha,hb⟩ := nearby (Q := fun w => if l then 1 < w 2 else w 2 < 1)
    hw (fun s => ![t,r.D*t,1 + Film.sign l*s,z])
    (by apply continuous_pi; intro k; fin_cases k <;> simp <;> fun_prop)
    (by simp [junction]) (by intro s hs; cases l <;> simp [Film.sign,hs])
  refine ⟨y,?_⟩
  filter_upwards [ha,ho.eventually_mem hb] with w he hy
  exact ⟨he.1,he.2,hy⟩

end Kasumi.Impact.Atlas.Rail
#print axioms Kasumi.Impact.Atlas.Rail.nearby
#print axioms Kasumi.Impact.Atlas.Rail.along_shock
#print axioms Kasumi.Impact.Atlas.Rail.along_seam
#print axioms Kasumi.Impact.Atlas.Rail.along_layer
