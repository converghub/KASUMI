import ImpactDiffuseFrontShearControl

/-!
The inverse uses actual one-sided Eulerian observables. It is a uniqueness statement only in
the two-signal ansatz at fixed medium, speed and compression ratio.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (V : Signal) (Ω : ℝ → ℝ) (b A : ℝ)

def Readings :=
  (∀ x, OnPlane D x → curl (body D P false) x 1 = Ω (x 0) ∧
    (body D P false).v x 2 = V.value (x 0)) ∧
  ∀ x, OnPlane D x → x 0 = b → (body D P false).F x 2 0 = A

theorem readings_iff : Readings D P V Ω b A ↔ Prescribed D P V Ω b A := by
  constructor
  · intro h
    have he (t : ℝ) : incident D P t = Ω t ∧ frontVelocity D P t = V.value t := by
      let z : X := ![t,D.speed*t,0,0]
      have hz : OnPlane D z := rfl
      obtain ⟨hw,hv⟩ := h.1 z hz
      exact ⟨(upstream D P z hz).symm.trans hw, (trace_values D P false z hz).2.symm.trans hv⟩
    let x : X := ![b,D.speed*b,0,0]
    exact ⟨funext fun t => (he t).1,funext fun t => (he t).2,
      (trace_values D P false x rfl).1.symm.trans (h.2 x rfl rfl)⟩
  intro h
  constructor
  · intro x hx
    rw [upstream D P x hx,h.1]
    exact ⟨rfl,(trace_values D P false x hx).2.trans (congrFun h.2.1 _)⟩
  intro x hx hb
  change tilt D P false x = _
  rw [(trace_values D P false x hx).1,hb,h.2.2]

theorem realize_traces (hΩ : Continuous Ω) : ∃! Q, Readings D Q V Ω b A := by
  simp only [readings_iff]
  exact inverse D V hΩ b A

theorem transmitted (h : Readings D P V Ω b A) (x : X) (hx : OnPlane D x) :
    curl (body D P true) x 1 = D.r*Ω (x 0) ∧
    (body D P true).v x 2 = V.value (x 0) ∧
    (body D P true).F x 2 0 = (body D P false).F x 2 0 := by
  have ht := (readings_iff D P V Ω b A).mp h
  rw [downstream D P x hx,ht.1]
  exact ⟨rfl,(imprint D P x hx).2.trans (h.1 x hx).2,(imprint D P x hx).1⟩

def rest : Signal := ⟨fun _ => 0,contDiff_const⟩

def laboratory (x : X) :=
  Real.sqrt (dot ((body D P false).v x) ((body D P false).v x)) / acousticSpeed D false

theorem lab_normal (x : X) (h : (body D P false).v x 2 = 0) :
    laboratory D P x = DiffuseFront.laboratory D := by
  change velocityZ D P false x = 0 at h
  simp +decide [laboratory,DiffuseFront.laboratory,dot,body,motion,h,
    Fin.sum_univ_three,←sq,Real.sqrt_sq_eq_abs]

theorem all_times (hΩ : Continuous Ω) :
    ∃ Q, (∀ x, OnPlane D x →
      laboratory D Q x = DiffuseFront.laboratory D ∧
      curl (body D Q false) x 1 = Ω (x 0) ∧
      curl (body D Q true) x 1 = D.r*Ω (x 0)) ∧
      (∀ x, OnPlane D x → x 0 = b → (body D Q false).F x 2 0 = A) := by
  obtain ⟨Q,hQ,_⟩ := realize_traces D rest Ω b A hΩ
  exact ⟨Q,fun x hx => ⟨lab_normal D Q x (hQ.1 x hx).2,
    (hQ.1 x hx).1,(transmitted D Q rest Ω b A hQ x hx).1⟩,hQ.2⟩

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.readings_iff
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.realize_traces
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.transmitted
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.lab_normal
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.all_times
