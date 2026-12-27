import FanWeakTrain

/-! An integral in laboratory coordinates, including interval integrability in space and time. The two scalar kernels are the tested PDE with its lateral fluxes, and the tested time density. -/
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

open MeasureTheory
open BuriedWeak (IntegralAt integral_congr_on bridge shifted reflected graft)
abbrev Density2 := Bool → ℝ → ℝ → ℝ

variable {t₀ t₁ : ℝ} {l d u : ℝ → ℝ} {f g q : Density2} {A B : ℝ}

def sliceD (l u : ℝ → ℝ) (f : Density2) (b : Bool) (t : ℝ) :=
  ∫ x in l t..u t, f b t x
def timeNet (l u : ℝ → ℝ) (f : Density2) (t₀ t₁ : ℝ) :=
  (∫ t in t₀..t₁, sliceD l u f true t) + sliceD l u f false t₀ - sliceD l u f false t₁

structure Domain (l u : ℝ → ℝ) (f : Density2) (t₀ t₁ value : ℝ) : Prop where
  finite : ∀ b, ∀ t ∈ Icc t₀ t₁, IntervalIntegrable (f b t) MeasureTheory.volume (l t) (u t)
  time : IntervalIntegrable (sliceD l u f true) MeasureTheory.volume t₀ t₁
  net : timeNet l u f t₀ t₁=value

variable (ht : t₀ ≤ t₁) (ha : Domain l d f t₀ t₁ A) (hb : Domain d u g t₀ t₁ B)
  (hh : ∀ b, ∀ t ∈ Icc t₀ t₁,
    IntegralAt (q b t) (l t) (u t) (sliceD l d f b t + sliceD d u g b t))

include ht ha hb hh
theorem joined : Domain l u q t₀ t₁ (A+B) := by
  have he (b : Bool) : EqOn (sliceD l u q b) (fun t => sliceD l d f b t + sliceD d u g b t)
      (Icc t₀ t₁) := fun _ h => (hh b _ h).result
  refine ⟨fun b t h => (hh b t h).finite,?_,?_⟩
  · apply (ha.time.add hb.time).congr
    rw [uIoc_of_le ht]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => (he true (Ioc_subset_Icc_self hx)).symm
  have hv := intervalIntegral.integral_congr (μ:=MeasureTheory.volume) (a:=t₀) (b:=t₁)
    (f:=sliceD l u q true) (g:=fun t => sliceD l d f true t + sliceD d u g true t)
    (by rw [uIcc_of_le ht]; exact he true)
  rw [timeNet,hv,intervalIntegral.integral_add ha.time hb.time,he false (left_mem_Icc.mpr ht),
    he false (right_mem_Icc.mpr ht),←ha.net,←hb.net]
  unfold timeNet
  ring

omit hh
theorem adjacent_domain (hl : ∀ t ∈ Icc t₀ t₁, l t ≤ d t) (hu : ∀ t ∈ Icc t₀ t₁, d t ≤ u t)
    (he : ∀ b, ∀ t ∈ Icc t₀ t₁, ∀ x,
      q b t x = if x ≤ d t then f b t x else g b t x) : Domain l u q t₀ t₁ (A+B) := by
  apply joined ht ha hb
  intro b t h
  rw [show q b t=fun x => if x ≤ d t then f b t x else g b t x from funext (he b t h)]
  exact bridge (fun _ x => x) (left:=f b t) (right:=g b t) (hl t h) (hu t h)
    ⟨ha.finite b t h,rfl⟩ ⟨hb.finite b t h,rfl⟩

omit hb
theorem remap {k w : ℝ → ℝ}
    (hv : ∀ b, ∀ t ∈ Icc t₀ t₁, IntegralAt (g b t) (k t) (w t) (sliceD l d f b t)) :
    Domain k w g t₀ t₁ A := by
  have he (b : Bool) : EqOn (sliceD k w g b) (sliceD l d f b) (Icc t₀ t₁) :=
    fun _ h => (hv b _ h).result
  refine ⟨fun b t h => (hv b t h).finite,?_,?_⟩
  · apply ha.time.congr
    rw [uIoc_of_le ht]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => (he true (Ioc_subset_Icc_self hx)).symm
  have hk : EqOn (sliceD k w g true) (sliceD l d f true) (uIcc t₀ t₁) := by
    rw [uIcc_of_le ht]
    exact he true
  rw [timeNet,intervalIntegral.integral_congr hk,he false (left_mem_Icc.mpr ht),
    he false (right_mem_Icc.mpr ht)]
  exact ha.net

end Kasumi.Fan
#print axioms Kasumi.Fan.joined
#print axioms Kasumi.Fan.adjacent_domain
#print axioms Kasumi.Fan.remap
