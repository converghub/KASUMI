import FanCurrent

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

variable (D c r : ℝ) (φ : Test4) (R : Rect) (Q : Current)
variable {t₀ t₁ : ℝ} (l u : Wall)

def stockAt (l u : Wall) (t : ℝ) :=
  ∫ x in l.pos t..u.pos t, rectI R (fun v => traceT D c r φ Q v t x)

def crossing (t₀ t₁ : ℝ) (l : Wall) :=
  ∫ t in t₀..t₁, rectI R (fun v => traceX D c r φ Q l v t)

def region (f : ℝ → ℝ → ℝ) (t₀ t₁ : ℝ) (l u : Wall) :=
  twoD l u t₀ t₁ f + stockAt D c r φ R Q l u t₀ - stockAt D c r φ R Q l u t₁

theorem normalTransport (hr : r^2=1) (ht : t₀ ≤ t₁)
    (hx : ∀ t ∈ Icc t₀ t₁, l.pos t ≤ u.pos t) :
    region D c r φ R Q (fun t x => rectI R (fun v => basic D c r φ Q v t x)) t₀ t₁ l u =
    crossing D c r φ R Q t₀ t₁ u - crossing D c r φ R Q t₀ t₁ l := by
  have h (v : Cross) :
      twoD l u t₀ t₁ (basic D c r φ Q v) +
        (∫ x in l.pos t₀..u.pos t₀, traceT D c r φ Q v t₀ x) -
        (∫ x in l.pos t₁..u.pos t₁, traceT D c r φ Q v t₁ x) =
      (∫ t in t₀..t₁, traceX D c r φ Q u v t) - (∫ t in t₀..t₁, traceX D c r φ Q l v t) :=
    weak_strip D c r (BuriedWeak.restrict φ v) hr ht (subset_univ _) l u (planarSolves Q v)
  have hc := basic_cont D c r φ Q
  have ha := BuriedWeak.twoD_cont l u (f:=basic D c r φ Q) hc t₀ t₁
  have hb (t : ℝ) := BuriedWeak.parameter (traceT_cont D c r φ Q t) (l.pos t) (u.pos t)
  have hd (w : Wall) := BuriedWeak.parameter (traceX_cont D c r φ Q w) t₀ t₁
  have he := across_eq R h
  rw [across_sub R (ha.add (hb t₀)) (hb t₁),across_add R ha (hb t₀),
    across_sub R (hd u) (hd l),
    across_moving R l u (f:=basic D c r φ Q) hc ht hx,
    across_interval R (traceT_cont D c r φ Q t₀) (hx t₀ (left_mem_Icc.mpr ht)),
    across_interval R (traceT_cont D c r φ Q t₁) (hx t₁ (right_mem_Icc.mpr ht)),
    across_interval R (traceX_cont D c r φ Q u) ht,
    across_interval R (traceX_cont D c r φ Q l) ht] at he
  exact he

end Kasumi.Fan
#print axioms Kasumi.Fan.normalTransport
