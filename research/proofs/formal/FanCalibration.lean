import FanPairRisk

/-! An additional signed integral of regular vorticity calibrates the shear coefficient for a nonempty train. This calibration concerns exact data. The sharp two-channel noise theorem assumes fixed calibration. -/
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
open intervalIntegral
open Buried (Gauge Train testSum measured transform)
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α r : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

variable (ha : α ≠ 0)

variable (T : Train a)

def axial (t : ℝ) (w : Field) (l u : ℝ) :=
  ∫ x in l..u, -ShearLift.curl (physical D B z w) t (r*x) 1 1
def axialHalf (t : ℝ) :=
  axial D B z r t (middle h α r) 0 (core a p t) +
  axial D B z r t (inlet h α r) (core a p t) (meet a p t) +
  axial D B z r t (buffer a p α r) (meet a p t) (outer t) +
  axial D B z r t (outerLayer r) (outer t) 2
def axialRead (t : ℝ) :=
  measured T (fun _ h => axialHalf h D B z α 1 t+axialHalf h D B z α (-1) t)
def recoverShear (a : Range) (N : ℕ) (t m : ℝ) := m/(2*N*load a*thin t)

theorem axial_interval (w : Field) (l u c : ℝ) (hl : l ≤ u)
    (hs : ∀ x ∈ Icc l u, Local w t (r*x)) (hv : ∀ x, w.base.vx t x=c) :
    axial D B z r t w l u=(u-l)*(c*thin t) := by
  have he (x : ℝ) (hx : x ∈ uIcc l u) :
      -ShearLift.curl (physical D B z w) t (r*x) 1 1=c*thin t := by
    change -ShearLift.curl (patch D B z w) t (r*x) 1 1=_
    rw [uIcc_of_le hl] at hx
    rw [curl D B z w t _ (hs x hx) 1]
    simp [hv]
  rw [axial,integral_congr (g:=fun _ => c*thin t) he,integral_const,smul_eq_mul]

include ht
include hr in
theorem axial_half :
    axialHalf h D B z α r t=α*load a*thin t := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Buried.partition h ht
  have hv (x : ℝ) (hx : x ∈ Icc 0 (core a p t)) : 0 ≤ r*(r*x) := by
    rw [←mul_assoc,←sq,hr,one_mul];exact hx.1
  rw [axialHalf,
    axial_interval D B z r _ _ _ (α*compressed p) h₁.le
      (fun x hx => middle_local h ht α r hr _ (hv x hx)) (fun _ => rfl),
    axial_interval D B z r _ _ _ (α*upstream p) h₂.le
      (fun x _ => inlet_local h ht α r hr (r*x)) (fun _ => rfl),
    axial_interval D B z r _ _ _ (α*guard a) h₃.le
      (fun x _ => buffer_local h ht α r hr (r*x)) (fun _ => rfl),
    axial_interval D B z r _ _ _ 0 h₄.le
      (fun x _ => outer_local ht r hr (r*x)) (fun _ => rfl)]
  linear_combination α*thin t*Buried.junction h t

theorem axial_sum :
    axialRead D B z α T t=2*T.points.length*load a*thin t*α := by
  rw [axialRead,transform _ _ (fun _ => α*load a*thin t+α*load a*thin t)
    (fun _ h => by rw [axial_half h ht D B z α _ (by norm_num),
      axial_half h ht D B z α _ (by norm_num)]),Buried.test_constant]
  ring

theorem calibrated_shear (hn : 0 < T.points.length) :
    recoverShear a T.points.length t (axialRead D B z α T t)=α := by
  have hl : 0 < load a := by linarith only [BuriedFV.load_gt a]
  have hb := thin_pos t
  rw [recoverShear,axial_sum ht D B z α T,mul_div_cancel_left₀ _ (by positivity)]

def sampled (t β : ℝ) :=
  let one := fun p (k : Admits a p) r =>
    [strip D B z β r t (middle k α r) 0 (core a p t),
     strip D B z β r t (inlet k α r) (core a p t) (meet a p t),
     strip D B z β r t (buffer a p α r) (meet a p t) (outer t),
     strip D B z β r t (outerLayer r) (outer t) 2]
  observePair (T.points.pmap (fun p k => one p k 1 ++ one p k (-1)) T.valid).flatten

omit ht in
theorem normalized (t : ℝ) :
    sampled D B z α T t α=signals D B z α T t := rfl

include ha in
theorem calibrated_result {H : List ℝ} (hs : Schedule a 0 H) (hn : 0 < T.points.length)
    (σ : Policy) :
    let β := recoverShear a T.points.length t (axialRead D B z α T t)
    estimate a β L σ H T.points.length t (sampled D B z α T t β)=actual D B z α L hL T σ H := by
  rw [calibrated_shear ht D B z α T hn]
  exact sensor_recovers D B z α L hL T σ hs ht ha

end Kasumi.Fan
#print axioms Kasumi.Fan.axial_interval
#print axioms Kasumi.Fan.axial_half
#print axioms Kasumi.Fan.axial_sum
#print axioms Kasumi.Fan.calibrated_shear
#print axioms Kasumi.Fan.normalized
#print axioms Kasumi.Fan.calibrated_result
