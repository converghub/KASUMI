import PressureWorkInterior
import PressureWorkWorst
import PressureWorkSolver

/-! The pressure at a trial parameter can be arbitrarily inaccurate if its energy shortfall is certified. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable (k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  (u : Vec E) (p : Vec V) (f : Vec E) (z : ℝ → Vec V) (R₂ : ℝ → ℝ)

def workAt (b : ℝ) :=
  if hb : b ∈ Domain then error (interpolate g k hb) u p f
    (solution (interpolate g k hb) u 0) else 0

def slopeAt (b : ℝ) := (variation g u p (z b-p)-variation k u p (z b-p))/2
def planeAt (b t : ℝ) :=
  offset g u p f-((1-t)*variation g u p (z b-p)+t*variation k u p (z b-p))/2
def oracle (b : ℝ) : Cut := ⟨planeAt g k u p f z b b,slopeAt g k u p z b,R₂ b/2⟩

theorem plane_line (b t : ℝ) :
    line (oracle g k u p f z R₂ b) b t=planeAt g k u p f z b t := by
  simp only [line,oracle,slopeAt,planeAt]
  ring

include hs hw

theorem storage_rate (b : ℝ) :
    slopeAt g k u p z b = (sqN (k.s-g.s) (z b)-sqN (k.s-g.s) p)/2 := by
  have hj := primal g u p (z b-p)
  have hk := primal k u p (z b-p)
  rw [add_sub_cancel,value,value,energy,energy] at hj hk
  rw [storage_increment g k hs hw,storage_increment g k hs hw,
    map_add (dot V _),map_add (dot V p),diag_dot,diag_dot,←common_G g k hs] at hk
  rw [slopeAt]
  unfold sqN
  linarith only [hj,hk]

theorem plane_gap (b t : ℝ) (ht : t ∈ Domain) :
    planeAt g k u p f z b t - workAt g k u p f t =
      energy (interpolate g k ht) (z b-solution (interpolate g k ht) u 0)/2 := by
  have he : convex t u u=u := by rw [convex]; module
  have hq := solved (interpolate g k ht) u 0
  rw [planeAt,workAt,dif_pos ht,offset_formula _ hq,path_offset g k ht hw,
    ←path_variation g k ht hs u u,he,tested_exact _ hq]
  ring

theorem oracle_ok (hb : ∀ b, ∀ h : b ∈ Domain, ∀ q, Solves (interpolate g k h) u q →
    energy (interpolate g k h) (z b-q) ≤ R₂ b) :
    Envelope (workAt g k u p f) (oracle g k u p f z R₂) := by
  constructor
  · intro b h
    have he := plane_gap g k hs hw u p f z b b h
    have hp := hb b h _ (solved _ _ 0)
    simp only [floorAt,oracle]
    linarith only [he,hp]
  intro b _ t ht
  rw [plane_line]
  apply sub_nonneg.mp
  rw [plane_gap g k hs hw u p f z b t ht]
  exact div_nonneg (energy_nn ..) zero_le_two

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.plane_line
#print axioms Kasumi.PressureWork.storage_rate
#print axioms Kasumi.PressureWork.plane_gap
#print axioms Kasumi.PressureWork.oracle_ok
