import ImpactDuration
import ImpactInteract

/-! The time marginals of the two dissipative volume measures. The
compressed and uncompressed parts exactly partition the initial mass,
even at the return time. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge MeasureTheory

variable (S : Stack) {f : ℝ → ℝ}

def waterMass := S.liquid.ρ * S.depth
def steelMass {S : Stack} (w : Window S) := S.solid.ρ * (w.right - S.depth)

theorem water_mass_pos : 0 < waterMass S := mul_pos S.liquid.density S.deep

theorem front_balance (t : ℝ) :
    S.water.post.ρ * width (path 0 0 S.water.v) (path 0 0 S.water.s) t +
    S.liquid.ρ * width (path 0 0 S.water.s) (still S.depth) t = waterMass S := by
  have h : S.water.post.ρ * (S.water.s-S.water.v) = S.liquid.ρ * S.water.s := by
    change S.liquid.ρ * S.liquid.r S.water.d * _ = _
    rw [mul_assoc]
    exact congrArg (S.liquid.ρ * ·) (S.liquid.mass S.water.strong.le)
  simp only [width,path_pos,still_pos,zero_add,sub_zero,waterMass]
  linear_combination t*h

theorem at_arrival : S.water.post.ρ * (S.depth - S.water.v * S.arrive) = waterMass S := by
  have h := front_balance S S.arrive
  simpa only [width,path_pos,still_pos,zero_add,sub_zero,S.timing,sub_self,mul_zero,add_zero]
    using h

theorem reverse_mass (h : Nonexpanding S) :
    (S.water.out S.load).ρ * (S.speed - S.water.rear S.load) =
      S.water.post.ρ * (S.water.v - S.water.rear S.load) := by
  rw [Stack.speed,S.water.speed_shock S.load h,Incident.rear,Incident.rise,max_eq_right h,
    Incident.out,dif_neg (not_lt.mpr h)]
  simp only [Fluid.post]
  have hm := S.water.post.mass h
  change S.water.post.ρ * S.water.post.r (S.water.delta S.load) * _ = _
  linear_combination S.water.post.ρ * hm

theorem return_balance (h : Nonexpanding S) (t : ℝ) :
    S.water.post.ρ * width (path 0 0 S.water.v) (reverseLine S) t +
      (S.water.out S.load).ρ * width (reverseLine S) (aligned S) t = waterMass S := by
  simp only [width,reverseLine,aligned,path_pos,zero_add,sub_zero]
  linear_combination (t-S.arrive) * reverse_mass S h + at_arrival S

theorem match_balance (h : S.water.delta S.load = 0) (t : ℝ) :
    S.water.post.ρ * width (path 0 0 S.water.v) (aligned S) t = waterMass S := by
  simp only [width,aligned,path_pos,S.speed_match h,zero_add,sub_zero]
  linear_combination at_arrival S

variable {S} (w : Window S)

theorem steel_mass_pos : 0 < steelMass w :=
  mul_pos S.solid.density (sub_pos.mpr w.right_gt)

theorem plate_balance (h : S.Oriented) (t : ℝ) :
    (S.solid.ρ / Solid.stretchRatio S.solid S.speed) *
        width (aligned S) (path S.depth S.arrive S.solid.c) t +
      (S.solid.ρ / Solid.stretchRatio S.solid 0) *
        width (path S.depth S.arrive S.solid.c) (still w.right) t =
      steelMass w := by
  have hl : (S.solid.c - S.speed) * (S.solid.ρ / Solid.stretchRatio S.solid S.speed) =
      S.solid.ρ * S.solid.c := Solid.swept_mass S.solid h 0
  have h₀ : Solid.stretchRatio S.solid 0 = 1 := by simp [Solid.stretchRatio]
  simp only [width,aligned,path_pos,still_pos,h₀,div_one,steelMass]
  linear_combination (t-S.arrive) * hl

theorem duration_cell (a e : ℝ) (f : ℝ → ℝ) (l r : Line)
    (ρ c : ℝ) (h : ∀ t, ρ * width l r t = c) :
    ρ * duration a e f l r = c * ∫ t in a..e, f t := by
  rw [duration,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [←mul_assoc,h]

theorem water_reduction {d : Setup} {a e : ℝ} {T : Ribbon}
    (h : Valid d a e T) (ha : a ≤ e) (hf : Continuous f) :
    distributed a e T (fun z => f (z 0)) = water (duration a e f) T := by
  unfold distributed
  induction T with
  | gas | solid => rfl
  | liquid l r A u => simp only [water,bulk_time ha h hf]
  | join L R c q ihL ihR =>
    rw [Valid] at h
    simp only [water,ihL h.1,ihR h.2.1]

theorem steel_reduction {d : Setup} {a e : ℝ} {T : Ribbon}
    (h : Valid d a e T) (ha : a ≤ e) (hf : Continuous f) :
    structural a e T (fun z => f (z 0)) = steel (duration a e f) T := by
  unfold structural
  induction T with
  | gas | liquid => rfl
  | solid l r A u => simp only [steel,bulk_time ha h.1 hf]
  | join L R c q ihL ihR =>
    rw [Valid] at h
    simp only [steel,ihL h.1,ihR h.2.1]

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.water_mass_pos
#print axioms Kasumi.Impact.Film.front_balance
#print axioms Kasumi.Impact.Film.at_arrival
#print axioms Kasumi.Impact.Film.reverse_mass
#print axioms Kasumi.Impact.Film.return_balance
#print axioms Kasumi.Impact.Film.match_balance
#print axioms Kasumi.Impact.Film.steel_mass_pos
#print axioms Kasumi.Impact.Film.plate_balance
#print axioms Kasumi.Impact.Film.duration_cell
#print axioms Kasumi.Impact.Film.water_reduction
#print axioms Kasumi.Impact.Film.steel_reduction
