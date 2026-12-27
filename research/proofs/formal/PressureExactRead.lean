import PressureExactPressure
import PressureExactSign

/-! Every runtime value and supporting slope is the corresponding real pressure quantity. The endpoint slope bound is used only to prove termination. -/
namespace Kasumi.PressureExact
open Finset PressureWork

def squareQ {I : Type*} [Fintype I] (w x : QVec I) := ∑ i, w i*x i*x i

theorem square_embed {I : Type*} [Fintype I] (w x : QVec I) :
    (squareQ w x:ℝ) = sqN (embed w) (embed x) := by
  rw [squareQ,sqN,bil_sum]
  simp [embed]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {a : Data V E} (c : Engine a)

def workQ (t : ℚ) (z : QVec V) :=
  let r := fun e => (a.w e)⁻¹
  (squareQ r a.u-squareQ r a.f-squareQ (storage a t) a.p-innerQ z (netQ c a.u))/2

def speedQ (a : Data V E) (z : QVec V) :=
  (squareQ (a.s₁-a.s₀) z-squareQ (a.s₁-a.s₀) a.p)/2

def observe (t : ℚ) : Reading :=
  let z := pressure c t
  ⟨workQ c t z,speedQ a z⟩

theorem primal_value {t : ℚ} (ht : (t:ℝ) ∈ Domain) {z : QVec V}
    (hz : Solves (interpolate (first a) (last a) ht) (embed a.u) (embed z)) :
    (workQ c t z:ℝ) = objective a t := by
  let g := interpolate (first a) (last a) ht
  have hm := path_data a t ht
  have he : R g = embed (fun e => (a.w e)⁻¹) := by
    funext e
    rw [R,show g.w=_ from hm.w,embed_at,embed_at,Rat.cast_inv]
  rw [objective,evaluated _ _ _ _ _ ht hz,work_eqn _ _ _ _ hz,hm.coeff,
    show R (interpolate _ _ ht)=_ from he,←net_embed c hm]
  simp only [workQ,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat,square_embed,inner_embed]

theorem value_observed (t : ℚ) (ht : (t:ℝ) ∈ Domain) :
    ((observe c t).value:ℝ) = objective a t :=
  primal_value c ht (pressure_solves c ht)

theorem slope_observed (t : ℚ) :
    ((observe c t).slope:ℝ) =
      rate (first a) (last a) (embed a.p) (embed (pressure c t)) := by
  simp only [observe,speedQ,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat,square_embed,embed_sub,rate]
  rfl

noncomputable def scale (a : Data V E) :=
  steepest (exactOracle (first a) (last a) (embed a.u) (embed a.p) (embed a.f))

theorem slope_limit (t : ℚ) (hl : (0:ℝ)<t) (hr : (t:ℝ)<1) :
    |((observe c t).slope:ℝ)| ≤ scale a := by
  have he := exact_cuts _ _ (layouts a) (weights a) (embed a.u) (embed a.p) (embed a.f)
  have hb := rate_bound he (fun _ _ => zero_div _) t ⟨hl.le,hr.le⟩
  rw [slope_observed,open_pressure c hl hr]
  simp only [exactOracle,oracle,storage_rate _ _ (layouts a) (weights a)] at hb
  exact hb

theorem calibrated_mesh : Calibrated (objective a) (observe c) (scale a) := by
  refine ⟨value_observed c,?_,?_,slope_limit c⟩
  · intro t ht b hb
    rw [slope_observed]
    exact rate_upper _ _ (layouts a) (weights a) (embed a.p) (embed a.f) ht
      (pressure_solves c ht) b hb
  intro t ht hp b hb
  rw [slope_observed]
  exact supporting_pressure c ht hp b hb

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.square_embed
#print axioms Kasumi.PressureExact.primal_value
#print axioms Kasumi.PressureExact.value_observed
#print axioms Kasumi.PressureExact.slope_observed
#print axioms Kasumi.PressureExact.slope_limit
#print axioms Kasumi.PressureExact.calibrated_mesh
