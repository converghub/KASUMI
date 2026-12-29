import ImpactWindowValidity

/-! A single split is shared across arbitrary profiles, arcs and moving probes. Their joint attainable readings are an open segment, or a point if every probe is invariant. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

open Control

variable {r : Rig} {k₀ : ℝ} {S : Material} {ι : Type*}

structure Sensor (r : Rig) where
  f : Profile
  c : Rim.Arc
  ws : List Wall
  a : ℝ
  b : ℝ
  sample : Rim.Sample r c ws a b
  work : ℝ
  channels : Fin 5 → ℝ

def response (S : Material) (v : Models r) (s : Sensor r) :=
  observe s.work s.channels (report r s.f s.c S s.ws s.a s.b (Stability.heat v))

def offset (o : Archive r) (s : Sensor r) :=
  observe s.work s.channels (mergedBook s.f s.c o s.ws s.a s.b)

def slope (s : Sensor r) := (s.channels 0-s.work)*sampleWeight r s.ws s.a s.b

theorem visible (s : Sensor r) : slope s ≠ 0 ↔ s.channels 0 ≠ s.work := by
  have hp : 0 < sampleWeight r s.ws s.a s.b := strictly_seen (Rim.sees s.sample)
  simp [slope,hp.ne',sub_eq_zero]

variable (h : MaterialConditions r k₀ S)
include h

theorem affine_response (v : Models r) (s : Sensor r) :
    response S v s = slope s * Stability.heat v + offset (common r S) s := by
  rw [response,(recorded s.f s.c h v s.sample).2,observe_swap,identical h v,offset,slope]
  ring

theorem simultaneous (ht : criticalSlip r ≤ r.d.V) (s : ι → Sensor r) (y : ι → ℝ) :
    (∃ v : Models r, inspect S v = common r S ∧ (∀ p d, Valid r p d S k₀ v) ∧
      ∀ i, response S v (s i) = y i) ↔
    ∃ q ∈ Ioo 0 (cap r), ∀ i, slope (s i)*q + offset (common r S) (s i) = y i := by
  constructor
  · rintro ⟨v,_,_,hy⟩
    exact ⟨_,heat_mem v,fun i => (affine_response h v (s i)).symm.trans (hy i)⟩
  rintro ⟨q,hq,hy⟩
  obtain ⟨v,hv,ho,hp⟩ := (exact_split h ht q).mpr hq
  exact ⟨v,ho,hp,fun i => by rw [affine_response h,hv,hy]⟩

theorem determines (s : Sensor r) (hs : s.channels 0 ≠ s.work) (v : Models r) :
    (response S v s - offset (inspect S v) s) / slope s = Stability.heat v := by
  rw [affine_response h,identical h v,add_sub_cancel_right,mul_div_cancel_left₀ _
    ((visible s).mpr hs)]

theorem transfer (s : Sensor r) (hs : s.channels 0 ≠ s.work) (u : Sensor r) (v : Models r) :
    response S v u = slope u * ((response S v s - offset (inspect S v) s) / slope s) +
      offset (inspect S v) u := by
  rw [determines h s hs v,identical h v,affine_response h]

theorem invariant (s : ι → Sensor r) :
    (∀ v u : Models r, ∀ i, response S v (s i) = response S u (s i)) ↔
      ∀ i, (s i).channels 0 = (s i).work := by
  constructor
  · intro hv i
    by_contra hi
    have ht := cap_pos r
    obtain ⟨v,hv₁⟩ := (exact_choice (positive_solid r) (cap r/3)).mpr
      ⟨by linarith,by linarith⟩
    obtain ⟨u,hu₁⟩ := (exact_choice (positive_solid r) (cap r/2)).mpr
      ⟨by linarith,by linarith⟩
    have he := hv v u i
    rw [affine_response h,affine_response h,hv₁,hu₁,add_left_inj] at he
    have hh := mul_left_cancel₀ ((visible (s i)).mpr hi) he
    linarith
  intro hs v u i
  simp [affine_response h,slope,hs]

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.visible
#print axioms Kasumi.Impact.Atlas.Rail.Window.affine_response
#print axioms Kasumi.Impact.Atlas.Rail.Window.simultaneous
#print axioms Kasumi.Impact.Atlas.Rail.Window.determines
#print axioms Kasumi.Impact.Atlas.Rail.Window.transfer
#print axioms Kasumi.Impact.Atlas.Rail.Window.invariant
