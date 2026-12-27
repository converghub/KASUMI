import FanGauge

/-! A single autonomous constitutive law on all positive states. Its inputs use phase 0 effective pressure and density, and the squared distance of the velocities of phases 0 and 1. No clock, resistance data or zone labels are inputs. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord
open EulerRay MovingPatch
open PhaseAffine (dot)

def resistance (P R a : ℝ) := 2*P*scale P R*(5-2*min 2 (max 1 a))/max (1/4) a
def autonomous (q : I → State V) :=
  SlipLink.resistance (resistance (q 0).p (q 0).ρ (PhaseDrag.dist2 (vel q) 0 1)) 1

theorem resistance_pos {P : ℝ} (hp : 0 < P) (R a : ℝ) : 0 < resistance P R a := by
  have hf : 0 < 5-2*min 2 (max 1 a) := by linarith only [min_le_left (2:ℝ) (max 1 a)]
  have hg := scale_pos P R
  exact div_pos (by positivity) (lt_max_of_lt_left (by norm_num))

theorem resistance_continuous {P R : ℝ} (hp : 0 < P) (hr : 0 < R) (a : ℝ) :
    ContinuousAt (fun v : (ℝ × ℝ) × ℝ => resistance v.1.1 v.1.2 v.2) ((P,R),a) := by
  have hg : ContinuousAt (fun v : (ℝ × ℝ) × ℝ => scale v.1.1 v.1.2) ((P,R),a) :=
    ContinuousAt.comp (f:=Prod.fst) (x:=((P,R),a)) (scale_continuous hp hr) continuousAt_fst
  have hd : max (1/4) a ≠ 0 := (lt_max_of_lt_left (by norm_num : (0:ℝ)<1/4)).ne'
  unfold resistance
  fun_prop (disch := first | exact hd | positivity)

theorem auto_law (q : I → State V) : PhaseDrag.Law (autonomous q) := by
  let K := resistance (q 0).p (q 0).ρ (PhaseDrag.dist2 (vel q) 0 1)
  have hk : 0 < K := resistance_pos (q 0).pressure _ _
  have hh := SlipShock.law (show (0:ℝ)<1 by norm_num)
  exact ⟨fun i l => congrArg (fun x => x*K) (hh.1 i l),
    fun i l => mul_nonneg (hh.2 i l) hk.le⟩

variable (D B z : ℝ) (w : Field) (t x : ℝ)
variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

def Recovered := scale (pressure w t) (density w t) = thin t

def physical : Patch I V A :=
  {patch D B z w with k := fun t x => autonomous (value D B z w t x)}

theorem recovers (h : Recovered w t) :
    autonomous (value D B z w t x) = link t (value D B z w t x) := by
  unfold Recovered at h
  simp [value,autonomous,link,resistance,coeff,state,j,s,h,factor,PhaseDrag.dist2,vel,Fin.sum_univ_three]

theorem autonomous_derivatives (h : Recovered w t) (l : Local w t x) :
    Solves (g L hL) (frame (planar D)) (physical D B z w) t x := by
  have e := solves D B z w t x L hL l
  refine ⟨?_,e.dt,e.dx,e.side,e.dy⟩
  simp only [physical,recovers D B z w t x h]
  exact e.pde

theorem actual_drag (h : Recovered w t) :
    MovingPatch.drag (physical D B z w) t x=2*dragK w t x*(w.a t x)^2 := by
  simp only [MovingPatch.drag,physical,recovers D B z w t x h]
  exact generation D B z w t x

theorem actual_drag_strict (h : Recovered w t) (l : Local w t x) :
    0 < MovingPatch.drag (physical D B z w) t x := by
  rw [actual_drag _ _ _ _ _ _ h]
  exact mul_pos (mul_pos (by norm_num) (dragK_pos ..)) l.active

theorem actual_rate (h : Recovered w t) (l : Local w t x) :
    MovingPatch.drag (physical D B z w) t x=4*pressure w t*(2*w.base.ux t x+thin t) := by
  rw [actual_drag _ _ _ _ _ _ h,mul_assoc,←l.work]
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.resistance_pos
#print axioms Kasumi.Fan.resistance_continuous
#print axioms Kasumi.Fan.auto_law
#print axioms Kasumi.Fan.recovers
#print axioms Kasumi.Fan.autonomous_derivatives
#print axioms Kasumi.Fan.actual_drag
#print axioms Kasumi.Fan.actual_drag_strict
#print axioms Kasumi.Fan.actual_rate
