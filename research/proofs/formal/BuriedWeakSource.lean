import BuriedWeakPositive

noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

open MeasureTheory
variable (P : Setup) (T : Train a) (ξ : ℝ)

variable (i : I) (m : Kind) (φ : Test4) (B : Rect)

def forcing4 (t X : ℝ) (w : Buried.Field) (x : ℝ) (u : Cross) :=
  source (g P.L P.hL) (value P.D P.b u.2 w t x) (w.ux t x) i m*φ.val ((t,X),u)

def forcing (t X : ℝ) (w : Buried.Field) (x : ℝ) :=
  BuriedWeak.across B (forcing4 P i m φ t X w x)

def advection (t X : ℝ) (w : Buried.Field) (x : ℝ) :=
  production P i m φ B t X w x - forcing P i m φ B t X w x

def fromBulk (t₀ t₁ : ℝ) := spacetime P T ξ (forcing P i m φ B) t₀ t₁
def transported4 (t₀ t₁ : ℝ) := spacetime P T ξ (advection P i m φ B) t₀ t₁

def currentTerm (t X : ℝ) (u : Cross) :=
  let q := stateAt P T ξ t X u.2
  let curr := fun n => stream n (g P.L P.hL i) (q i) m
  let e : Event := ((t,X),u)
  curr (EulerRay.time V)*partialAt φ τ e + curr (ray 0)*partialAt φ ex e +
  curr yAxis*partialAt φ ey e + curr zAxis*partialAt φ ez e

theorem bulk_source (t₀ t₁ : ℝ) :
    fromBulk P T ξ i m φ B t₀ t₁ =
      ∫ t in t₀..t₁, ∫ X in ξ+P.D*t..finish T ξ+P.D*t,
        BuriedWeak.across B (fun u =>
          source (g P.L P.hL) (stateAt P T ξ t X u.2) (gradientAt P T ξ t X) i m *
            φ.val ((t,X),u)) := rfl

variable {P} (hc : Continuous P.b)
include hc

theorem forcing_cont {Ω : Type*} [TopologicalSpace Ω]
    (hw : Global w) {t X x : Ω → ℝ} {u : Ω → Cross}
    (ht : Continuous t) (hX : Continuous X) (hx : Continuous x) (hu : Continuous u) :
    Continuous fun q => forcing4 P i m φ (t q) (X q) w (x q) (u q) :=
  (source_cont hc hw ht hx hu.snd i m).mul ((test_cont φ).comp ((ht.prodMk hX).prodMk hu))

theorem forcing_regular : SmoothKernel (forcing P i m φ B) := by
  intro w hw
  exact across_cont B (f:=fun q : (ℝ × ℝ) × ℝ => forcing4 P i m φ q.1.1 q.1.2 w q.2)
    (forcing_cont i m φ hc hw continuous_fst.fst.fst continuous_fst.fst.snd
      continuous_fst.snd continuous_snd)

theorem advection_regular : SmoothKernel (advection P i m φ B) :=
  fun hw => (production_regular hc i m φ B hw).sub (forcing_regular i m φ B hc hw)

theorem advective_form (t X : ℝ) :
    kernelAt P T ξ (advection P i m φ B) t X =
      BuriedWeak.across B (currentTerm P T ξ i m φ t X) := by
  let s := sample P T ξ t X
  have hw : Global s.field := sample_global P T ξ t X
  have hi : Continuous (interior4 P i m φ t X s.field s.localX) :=
    interior_cont hc hw continuous_const continuous_const continuous_const continuous_id i m φ
  have hs : Continuous (forcing4 P i m φ t X s.field s.localX) :=
    forcing_cont i m φ hc hw continuous_const continuous_const continuous_const continuous_id
  unfold kernelAt evaluate advection production forcing
  rw [←across_sub B hi hs]
  apply across_eq
  intro u
  simp only [interior4,normal4,forcing4,currentTerm,stateAt,flux,s]
  ring

theorem transport_formula (t₀ t₁ : ℝ) :
    transported4 P T ξ i m φ B t₀ t₁ =
      ∫ t in t₀..t₁, ∫ X in ξ+P.D*t..finish T ξ+P.D*t,
        BuriedWeak.across B (currentTerm P T ξ i m φ t X) := by
  unfold transported4 spacetime spatial
  simp only [advective_form T ξ i m φ B hc]

variable {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)
include ht hj
theorem separate_sources :
    tested P T ξ i m φ B t₀ t₁ =
    transported4 P T ξ i m φ B t₀ t₁ + fromBulk P T ξ i m φ B t₀ t₁ := by
  unfold tested transported4 advection fromBulk
  rw [spacetime_sub P T ξ ht hj (production_regular hc i m φ B)
    (forcing_regular i m φ B hc),sub_add_cancel]

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.bulk_source
#print axioms Kasumi.BuriedWeak.forcing_cont
#print axioms Kasumi.BuriedWeak.forcing_regular
#print axioms Kasumi.BuriedWeak.advection_regular
#print axioms Kasumi.BuriedWeak.advective_form
#print axioms Kasumi.BuriedWeak.transport_formula
#print axioms Kasumi.BuriedWeak.separate_sources
