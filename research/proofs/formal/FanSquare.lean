import FanSqrt

/-! The material coordinate records the crossing time. A logarithm supplies the missing upstream slip history after compression. -/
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

def cold (a : Range) (p θ t : ℝ) := seed a p - 4*θ*log (span t)
def mark (a : Range) (p u : ℝ) := start a+compressed p*u/(p-1)
def hot (a : Range) (p t u : ℝ) := cold a p (postT p) t + 4*jump p*log (mark a p u)
def edge (t : ℝ) := 1-12*t
def grad (a : Range) (p u : ℝ) := 4*jump p*(compressed p/(p-1)/mark a p u)
def source (θ t : ℝ) := -4*θ*thin t
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))

include ht in
theorem edge_bound : edge t ∈ Icc (1/4:ℝ) 1 := by
  unfold edge
  exact ⟨by linarith only [ht.2,window_lt a],by linarith only [ht.1]⟩

theorem cold_change (a : Range) (p θ : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (cold a p θ) (source θ t) t := by
  have hp : HasDerivAt span 1 t := (hasDerivAt_id' t).const_add 1
  convert (((hp.log (span_pos ht).ne').const_mul (4*θ)).const_sub (seed a p)) using 1
  rw [source,density_thin ht,span,one_div]
  ring

include h
theorem mark_pos {u : ℝ} (hu : 0 ≤ u) : 1/2 < mark a p u :=
  lt_of_lt_of_le (start_lower a) (le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (rho_post (strong h)).le hu) (sub_pos.mpr (strong h)).le))

theorem mark_shock (t : ℝ) : mark a p (core a p t) = span t := by
  have hp := sub_pos.mpr (strong h)
  rw [mark,(Buried.inside h t).1,start,lag,span]
  field_simp
  ring

theorem amplitude_match (t : ℝ) : hot a p t (core a p t) = cold a p (preT p) t := by
  rw [hot,mark_shock h]
  unfold cold jump
  ring

theorem gradient (r x t : ℝ) (hx : 0 ≤ r*x) :
    HasDerivAt (fun u => hot a p t (r*u)) (grad a p (r*x)*r) x := by
  have e : 0 < mark a p (r*x) := by linarith only [mark_pos h hx]
  have hm : HasDerivAt (fun u => mark a p (r*u)) (compressed p*(r*1)/(p-1)) x :=
    ((((hasDerivAt_id' x).const_mul r).const_mul (compressed p)).div_const (p-1)).const_add (start a)
  convert (((hm.log e.ne').const_mul (4*jump p)).const_add (cold a p (postT p) t)) using 1
  unfold grad
  ring

include ht
theorem cold_bound {θ : ℝ} (hl : 0 < θ) (hu : θ ≤ ceiling a) :
    10+12*ceiling a ≤ cold a p θ t := by
  have hh := seed_lower h
  unfold reserve at hh
  unfold cold
  linarith only [hh,hu,mul_le_mul_of_nonneg_left (log_upper ht) hl.le]

theorem cold_floor {θ : ℝ} (hl : 0 < θ) (hu : θ ≤ ceiling a) :
    2 ≤ cold a p θ t :=
  le_trans (by linarith only [ceiling_pos a]) (cold_bound h ht hl hu)

theorem hot_floor {u : ℝ} (hu : 0 ≤ u) : 2 ≤ hot a p t u := by
  have he := mul_le_mul_of_nonneg_left (log_lower (mark_pos h hu)) (jump_pos h).le
  have hh : jump p ≤ ceiling a := by unfold jump; linarith only [preT_pos h,postT_bound h]
  unfold hot
  linarith only [ceiling_pos a,cold_bound h ht (postT_pos h) (postT_bound h),he,hh]

end Kasumi.Fan
#print axioms Kasumi.Fan.edge_bound
#print axioms Kasumi.Fan.cold_change
#print axioms Kasumi.Fan.mark_pos
#print axioms Kasumi.Fan.mark_shock
#print axioms Kasumi.Fan.amplitude_match
#print axioms Kasumi.Fan.gradient
#print axioms Kasumi.Fan.cold_bound
#print axioms Kasumi.Fan.cold_floor
#print axioms Kasumi.Fan.hot_floor
