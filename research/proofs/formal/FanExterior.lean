import FanBarrier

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

open BuriedWeak (Test4 Event Cross Rect Wall τ ex ey ez partialAt test_cont derivative_cont
  twoD lab weak_strip across_sub across_add across_interval across_moving across_eq
  ray yAxis zAxis stream Kind times fixed shock contact movingEdge)
open EulerRay (Axis)
open StiffPhase (EOS)
local notation "rectI" => BuriedWeak.across

open Filter Topology
variable (D B : ℝ) (i : I)
variable {a : Range} {p t x : ℝ} (h : Admits a p) (ht : t ∈ times a)
variable (α r : ℝ) (v : Cross)

def safeCold (a : Range) (p θ : ℝ) (e : Event) :=
  seed a p - 4*θ*safeLog (span e.1.1)

def safeHot (a : Range) (p r : ℝ) (e : Event) :=
  safeCold a p (postT p) e + 4*jump p*safeLog (mark a p (r*e.1.2))

theorem safeCold_C1 (a : Range) (p θ : ℝ) : ContDiff ℝ 1 (safeCold a p θ) :=
  contDiff_const.sub (contDiff_const.mul
    (safeLog_C1.comp (contDiff_const.add contDiff_id.fst.fst)))

theorem safeHot_C1 (a : Range) (p r : ℝ) : ContDiff ℝ 1 (safeHot a p r) :=
  (safeCold_C1 a p (postT p)).add (contDiff_const.mul
    (safeLog_C1.comp (contDiff_const.add
      ((contDiff_const.mul (contDiff_const.mul contDiff_id.fst.snd)).div_const _))))

variable {e : Event} (he : e.1.1 ∈ times a)

theorem safeCold_eq {a : Range} {p θ : ℝ} (he : 1/2 < span e.1.1) :
    safeCold a p θ e = cold a p θ e.1.1 := by
  rw [safeCold,safeLog,threshold_eq he,cold]

include h he
theorem safeCold_high {θ : ℝ} (hl : 0 < θ) (hu : θ ≤ ceiling a) :
    1/8 < safeCold a p θ e := by
  rw [safeCold_eq (show 1/2 < span e.1.1 by unfold span; linarith only [he.1])]
  linarith only [cold_floor h he hl hu]

theorem safeHot_near (hx : 0 ≤ r*e.1.2) :
    ∀ᶠ y in 𝓝 e, safeHot a p r y = hot a p y.1.1 (r*y.1.2) := by
  have hc : Continuous (fun y : Event => mark a p (r*y.1.2)) := by unfold mark; fun_prop
  have hm := hc.continuousAt.eventually (lt_mem_nhds (mark_pos h hx))
  filter_upwards [span_near he.1,hm] with y hy hz
  rw [safeHot,safeCold_eq hy,safeLog,threshold_eq hz,hot]

end Kasumi.Fan
#print axioms Kasumi.Fan.safeCold_C1
#print axioms Kasumi.Fan.safeHot_C1
#print axioms Kasumi.Fan.safeCold_eq
#print axioms Kasumi.Fan.safeCold_high
#print axioms Kasumi.Fan.safeHot_near
