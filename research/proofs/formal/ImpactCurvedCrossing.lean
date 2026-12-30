import ImpactCurvedAdaptive
import ImpactCurvedCurl
import ImpactCurvedScale

/-! A concrete global class of inviscid gas solutions. The graph can
bend by a finite amount. Even with a genuine velocity and density jump
all along the sheet, the incident vorticities at the moving intersection
are free. This construction specifies the incident fields. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

def parabola (A B : ℝ) : Sheet :=
  ⟨fun z => A*z^2+B,(contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const⟩

theorem bent (A B : ℝ) (ha : A ≠ 0) :
    ¬∃ b c : ℝ, ∀ z, (parabola A B).h z = b*z+c := by
  rintro ⟨b,c,h⟩
  apply ha
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h (-1)
  simp only [parabola] at h₀ h₁ h₂
  linarith

def doubleSound : Profile := ⟨fun _ => 2,contDiff_const,fun _ => by norm_num⟩

variable (H : Sheet) (f g : Profile) (p : Params) (D : ℝ)

theorem solution :
    Flow.CoupledLaw (mesh H f g p D) (loads p D) univ ∧
    Flow.SmoothFlux (mesh H f g p D) ∧
    Flow.Distribution (mesh H f g p D) (loads p D) univ ∧
    Flow.MeasurableHeat (mesh H f g p D) (loads p D) ∧
    ∀ φ, Test φ →
      Flow.observed (mesh H f g p D) φ - Flow.work (mesh H f g p D) (loads p D) φ =
        ∑ i, Flow.heats (mesh H f g p D) (loads p D) φ i ∧
      Flow.heats (mesh H f g p D) (loads p D) φ =
        ![Crossing.heatFactor p * area (shock D) (sound H f g) φ,0,0,0,0] :=
  ⟨law H f g p D,smooth H f g p D,distribution H f g p D,measurable_heat H f g p D,
    fun _ hp => ⟨five H f g p D hp,heating H f g p D hp⟩⟩

theorem realized {ι : Type} [Fintype ι] (S : Finset ℝ) (φ : ι → Scalar)
    (hp : ∀ i, Test (φ i)) (z ωL ωR : ℝ) :
    ∃ u v : Profile,
      Flow.CoupledLaw (mesh H u v p D) (loads p D) univ ∧
      Flow.Distribution (mesh H u v p D) (loads p D) univ ∧
      (∀ x, u.u x < v.u x) ∧
      (∀ y ∈ insert (H.h z) S, u.u y = 1 ∧ v.u y = 2) ∧
      (∀ i, identical H Crossing.flat doubleSound p D u v (φ i)) ∧
      (∀ r, sheetJump H u v p D (up p) r ≠ 0 ∧ sheetJump H u v p D (down p) r ≠ 0) ∧
      (∀ (s : Side) (x : X), (Crossing.branch u p s D).ρ x ≠ (Crossing.branch v p s D).ρ x) ∧
      ∀ t, Crossing.curlZ (Crossing.branch u p (up p) D) (crossing H D t z) = ωL ∧
        Crossing.curlZ (Crossing.branch v p (up p) D) (crossing H D t z) = ωR := by
  obtain ⟨u,v,hi,hs,hbu,hbv,_,_,hω⟩ :=
    finite_blind H Crossing.flat doubleSound p D S φ hp z ωL ωR (1/4) (by norm_num)
  have sep (x : ℝ) : u.u x < v.u x := by
    have a : |u.u x - 1| < 1/4 * 1 := hbu x
    have b : |v.u x - 2| < 1/4 * 2 := hbv x
    linarith only [(abs_lt.mp a).2,(abs_lt.mp b).1]
  refine ⟨u,v,law H u v p D,distribution H u v p D,sep,hs,hi,
    fun r => ?_,fun s x => (density_jump u v p D s x).mpr (sep _).ne,
    hω⟩
  have h := (incident_jump H u v p D r).mpr (sep _).ne
  refine ⟨h,fun e => h ?_⟩
  rw [slip_ratio,e,mul_zero]

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.bent
#print axioms Kasumi.Impact.Atlas.Curved.solution
#print axioms Kasumi.Impact.Atlas.Curved.realized
