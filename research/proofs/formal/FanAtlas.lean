import FanStream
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

def readField (w : Field) (e : Event) := value D B e.2.2 w e.1.1 e.1.2 i

structure Atlas (w : Field) where
  extension : Event → State V
  regular : SmoothValue extension

def Covers {w : Field} (A : Atlas w) (e : Event) :=
  A.extension =ᶠ[𝓝 e] readField D B i w

def quietAtlas {ρ P : ℝ} (hρ : 0 < ρ) (hP : 0 < P) (u g k : ℝ)
    (w : Field) (f : Event → ℝ) (hf : ContDiff ℝ 1 f) : Atlas w where
  extension e := state (mul_pos hρ (safeThin_pos e.1.1)) (mul_pos hP (safeThin_pos e.1.1))
    (D+u) B ((e.2.2+(g+k*(e.1.2-u*e.1.1)))*safeThin e.1.1) (r*safeRoot (f e)) i
  regular := by
    have hc : ContDiff ℝ 1 (fun e : Event => safeThin e.1.1) :=
      safeThin_C1.comp contDiff_id.fst.fst
    refine ⟨contDiff_const.mul (contDiff_const.mul hc),
      contDiff_const.mul (contDiff_const.mul hc),?_⟩
    intro d
    fin_cases d
    · exact contDiff_const
    · exact contDiff_const.add (contDiff_const.mul (contDiff_const.mul (safeRoot_C1.comp hf)))
    exact (show ContDiff ℝ 1 (fun e : Event => e.2.2+(g+k*(e.1.2-u*e.1.1))) from
      contDiff_id.snd.snd.add (contDiff_const.add (contDiff_const.mul
        (contDiff_id.fst.snd.sub (contDiff_const.mul contDiff_id.fst.fst))))).mul hc

theorem quiet_covers {ρ P : ℝ} (hρ : 0 < ρ) (hP : 0 < P) (u g k : ℝ)
    (S a₀ a₁ : ℝ → ℝ → ℝ) (f : Event → ℝ) (hf : ContDiff ℝ 1 f)
    {e : Event} (he : 0 ≤ e.1.1) (hl : 1/8 < f e)
    (ha : ∀ᶠ y in 𝓝 e, f y = S y.1.1 y.1.2) :
    Covers D B i (quietAtlas D B i r hρ hP u g k
      (lift (Buried.quiet hρ hP u g k) r S a₀ a₁) f hf) e := by
  have hp := hf.continuous.continuousAt.eventually (lt_mem_nhds hl)
  unfold Covers
  filter_upwards [span_near he,ha,hp] with y hy hh hz
  simp only [quietAtlas,safeThin_eq hy,safeRoot_eq hz,←hh,readField,value,density,pressure,
    lift,Buried.quiet,state]

end Kasumi.Fan
#print axioms Kasumi.Fan.quiet_covers
