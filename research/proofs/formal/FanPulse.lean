import FanPhysicalFlux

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

variable {a : Range} {p t : ℝ} (h : Admits a p)
variable (D B α c r : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I) (m : Kind)
variable (φ : Test4) (R : Rect)
variable {t₀ t₁ : ℝ} (hr : r^2=1) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)

open Buried (inward wave)

def irrHeat (i : I) (p t : ℝ) := j i*rate p*thin t/2
def revHeat (L : I → ℝ) (i : I) (p t : ℝ) := j i*(p+1)*thin t/2-L i-irrHeat i p t
def entropySheet (i : I) (p t : ℝ) := j i*(p-1)*thin t*Jump.entropy 2 p
def pulseRate (L : I → ℝ) (i : I) (p t : ℝ) : Kind → ℝ
  | .mass | .momentum _ | .energy => 0
  | .internal => revHeat L i p t + irrHeat i p t
  | .entropy => entropySheet i p t

theorem pulse_zero (hc : BuriedWeak.conservative m) (p t : ℝ) : pulseRate L i p t m = 0 := by
  cases m <;> simp_all only [BuriedWeak.conservative,pulseRate]

theorem ratio_effective (z t : ℝ) :
    (after (t:=t) h D B z α r i).p/(before (t:=t) h D B z α r i).p=p := by
  change (j i*(p*thin t))/(j i*(1*thin t))=p
  have hh := thin_pos t
  have hi := SlipShock.j_pos i
  field_simp
  ring

include hr
theorem entropy_jump (z t : ℝ) :
    FrontHeat.entropyFlux (g L hL i) (inward r) (wave D r p) (after (t:=t) h D B z α r i) -
    FrontHeat.entropyFlux (g L hL i) (inward r) (wave D r p) (before (t:=t) h D B z α r i) =
      entropySheet i p t := by
  have hh := through h D B z α r hr L hL t
  have hm : 0 < NormalTrace.j (inward r) (wave D r p) (before (t:=t) h D B z α r i) := by
    rw [hh.mass]
    exact mul_pos (mul_pos (SlipShock.j_pos i) (sub_pos.mpr (strong h))) (thin_pos t)
  have he := FrontHeat.compress (hh.front i).2.1 (hh.front i).1 (hh.pressure i) hm
  rw [he.2.2.2.2.2.1,ratio_effective,hh.mass]
  simp [g,entropySheet]

theorem pulse_transfer (z t : ℝ) :
    stream (BuriedWeak.normalIn D r p) (g L hL i) (after (t:=t) h D B z α r i) m -
    stream (BuriedWeak.normalIn D r p) (g L hL i) (before (t:=t) h D B z α r i) m =
      pulseRate L i p t m := by
  have hh := through h D B z α r hr L hL t
  cases m with
  | internal =>
    have he := (FrontHeat.splitBoth (.inl (hh.front i))).1
    rw [hh.heat,hh.work] at he
    exact he
  | entropy => exact entropy_jump h D B α r L hL i hr z t
  | _ =>
    rw [pulse_zero _ _ _ (by trivial)]
    exact sub_eq_zero.mpr (BuriedWeak.rh_transfer (by trivial) (hh.front i).1).symm

omit hr
include h
theorem entropySheet_pos (t : ℝ) : 0 < entropySheet i p t := by
  let l : I → ℝ := fun _ => 0
  have hl : ∀ k, 0 ≤ l k := fun _ => le_rfl
  rw [←entropy_jump h 0 0 0 1 l hl i (by norm_num) 0 t]
  exact sub_pos.mpr ((through h 0 0 0 0 1 (by norm_num) l hl t).entropy i)

end Kasumi.Fan
#print axioms Kasumi.Fan.pulse_zero
#print axioms Kasumi.Fan.ratio_effective
#print axioms Kasumi.Fan.entropy_jump
#print axioms Kasumi.Fan.pulse_transfer
#print axioms Kasumi.Fan.entropySheet_pos
