import ImpactStack

/-! At an exact match remove the artificial zero-amplitude wave. In
particular the liquid need not issue a return signal. -/
noncomputable section
namespace Kasumi.Impact.Incident
open Coupled Wedge

variable (i : Incident) (b : Load) (f : ℝ → ℝ) (x t : ℝ) (l r : Line)

def track : Row :=
  if i.delta b = 0 then Row.cell l r (i.before f x t) else i.packet b f x t l r

theorem track_ends :
    (i.track b f x t l r).west = l ∧ (i.track b f x t l r).east = r ∧
    (i.track b f x t l r).first = i.before f x t ∧
    (i.track b f x t l r).last = i.after b f x t := by
  unfold track
  split
  · rename_i h
    exact ⟨rfl,rfl,rfl,(i.after_match b f x t h).symm⟩
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem track_valid {a e : ℝ} (hf : ContDiff ℝ 2 f) (ha : t ≤ a)
    (hu : i.delta b = 0 → Ordered a e l r)
    (hl : i.delta b ≠ 0 → Ordered a e l (path x t (i.rear b)))
    (hr : Ordered a e (path x t (i.tip b)) r) :
    (i.track b f x t l r).valid a e := by
  unfold track
  split
  · rename_i h
    exact (i.before_smooth f x t hf).panel (hu h)
  rename_i h
  exact i.packet_valid b f x t hf ha (hl h) hr

theorem track_start (j : Channel) (φ : Scalar) (hr : Wedge.pos r t = x) :
    (i.track b f x t l r).sectionAt j φ t =
      slice t (Wedge.pos l t) x (test φ (j.flow (i.before f x t))) := by
  unfold track
  split
  · simp only [Row.sectionAt,Row.volume,hr]
  rw [packet_start,hr,slice_zero,add_zero]

theorem track_heat (φ : Scalar) (a e : ℝ) :
    (i.track b f x t l r).heat a e φ =
      span a e (path x t (i.tip b)) φ * i.reflectHeat b := by
  unfold track
  split
  · rename_i h
    rw [(i.no_source b h.le).2,mul_zero]
    rfl
  exact packet_heat i b f x t l r φ a e

theorem track_reversible (φ : Scalar) (a e : ℝ) :
    let p := i.track b f x t l r
    p.reversible a e φ =
      p.compression a e φ + span a e (path x t (i.tip b)) φ * i.reflectWork b := by
  unfold track
  split
  · rename_i h
    rw [(i.no_source b h.le).1,mul_zero]
    rfl
  simp [packet,Row.reversible,Row.surfaces,Row.east]

end Kasumi.Impact.Incident
#print axioms Kasumi.Impact.Incident.track_ends
#print axioms Kasumi.Impact.Incident.track_valid
#print axioms Kasumi.Impact.Incident.track_start
#print axioms Kasumi.Impact.Incident.track_heat
#print axioms Kasumi.Impact.Incident.track_reversible
