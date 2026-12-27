import PressureExactTilt
import PressureWorkCompress

/-! Eliminate the bracket by mixing two computed pressures. Both endpoint trial quadratics of this one pressure are bounded by the final local cap. -/
noncomputable section
namespace Kasumi.PressureExact
open PressureWork

theorem line_bound {s b t r d e U Y : ℝ} (hr : 0 ≤ r)
    (hy : Y ≤ U+(b-t)*d) (hd : Drift s b r d e ≤ 0) :
    (1-r)*(U+(s-t)*d)+r*(Y+(s-b)*e) ≤ U+(b-t)*d := by
  unfold Drift at hd
  linarith only [mul_le_mul_of_nonneg_left hy hr,hd]

variable {V E : Type*} [Fintype V] [Fintype E]
    (g k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
    {u : Vec E} (p : Vec V) (f : Vec E)
    {z y : Vec V} {t b r : ℝ} (ht : t ∈ Domain) (hb : b ∈ Domain)
    (hz : Solves (interpolate g k ht) u z) (hy : Solves (interpolate g k hb) u y)

theorem convex_error (u : Vec E) (z y : Vec V) (hr : r ∈ Domain) :
    error g u p f (convex r z y) ≤ (1-r)*error g u p f z + r*error g u p f y := by
  rw [error_mix]
  exact sub_le_self _ (div_nonneg (mul_nonneg (mul_nonneg hr.1 (sub_nonneg.mpr hr.2))
    (energy_nn _ _)) zero_le_two)

include hs hw hz

theorem outer_lines :
    error g u p f z=workAt g k u p f t+(0-t)*rate g k p z ∧
    error k u p f z=workAt g k u p f t+(1-t)*rate g k p z := by
  have he := plane_gap g k hs hw u p f (fun _ => z) t t ht
  rw [plane_trial g k hs hw,any_gauge _ u hz (solved ..)] at he
  have hh := rise g k hs hw p f u z
  have hi := congrArg (fun x => t*x) hh
  dsimp only at hi
  constructor <;> linarith only [he,hh,hi]

include hy

theorem pressure_cap (hr : r ∈ Domain)
    (hd : ∀ s ∈ Domain, Drift s b r (rate g k p z) (rate g k p y) ≤ 0) :
    worstTrial g k u p (convex r z y) f ≤ workAt g k u p f t+(b-t)*rate g k p z := by
  have hm := rate_upper g k hs hw p f ht hz b hb
  obtain ⟨h₀,h₁⟩ := outer_lines g k hs hw p f ht hz
  obtain ⟨h₂,h₃⟩ := outer_lines g k hs hw p f hb hy
  refine max_le ((convex_error g p f u z y hr).trans ?_)
    ((convex_error k p f u z y hr).trans ?_)
  · rw [h₀,h₂]
    exact line_bound hr.1 hm (hd 0 ⟨le_rfl,zero_le_one⟩)
  rw [h₁,h₃]
  exact line_bound hr.1 hm (hd 1 ⟨zero_le_one,le_rfl⟩)

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.line_bound
#print axioms Kasumi.PressureExact.convex_error
#print axioms Kasumi.PressureExact.outer_lines
#print axioms Kasumi.PressureExact.pressure_cap
