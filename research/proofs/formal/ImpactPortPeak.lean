import ImpactPortAmplify

/-! The worst spatial coefficient has a unique interior maximum in step size. Its location is exactly one relaxation time. -/
noncomputable section
namespace Kasumi.Impact.Port
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

variable {u h T B x y a b γ κ ν k : ℝ} {R L : ℝ → ℝ} {w : ℕ → ℝ} {n m j : ℕ}

def profile (x : ℝ) := 2*(1+x)^4*Real.exp (-x)/(2+3*x+2*x^2)
def peak : ℝ := 32/(7*Real.exp 1)
def worst : ℝ := 3+2*peak

theorem profile_d (hx : 0 ≤ x) : HasDerivAt profile
    (2*(1+x)^3*Real.exp (-x)*(1-x)*(3+3*x+2*x^2)/(2+3*x+2*x^2)^2) x := by
  have d := hasDerivAt_id' x
  convert (((((d.const_add 1).pow 4).const_mul 2).mul d.neg.exp).div
    (((d.const_mul 3).const_add 2).add ((d.pow 2).const_mul 2))
    (by dsimp; positivity)) using 1
  ring

theorem up : StrictMonoOn profile (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hx => (profile_d hx.1).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  rw [(profile_d hx.1.le).deriv]
  have hp := sub_pos.mpr hx.2
  have hq := hx.1
  positivity

theorem down : StrictAntiOn profile (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun _ hx => (profile_d (zero_le_one.trans hx)).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Ici] at hx
  have ht : 1 < x := hx
  have hp := zero_lt_one.trans ht
  rw [(profile_d hp.le).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ht)) (by positivity)) (by positivity)

theorem at_peak : profile 1 = peak := by
  rw [profile,peak,Real.exp_neg]
  ring

theorem worst_spatial (hh : 0 < h) (hn : 0 < n) (hj : 0 < j) :
    rho h n j ≤ peak := by
  refine (rho_capped hh hn hj).trans ?_
  rw [rho_first hh,←at_peak]
  rcases le_total h 1 with hl|hl
  · exact up.monotoneOn (show h ∈ Icc 0 1 from ⟨hh.le,hl⟩) ⟨zero_le_one,le_rfl⟩ hl
  exact down.antitoneOn left_mem_Ici hl hl

theorem peak_exact : rho 1 1 1 = peak := (rho_first one_pos).trans at_peak

theorem worst_large : 5 < worst := by
  have ht := up (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) zero_lt_one
  rw [at_peak,show profile 0 = 1 by norm_num [profile]] at ht
  unfold worst
  linarith only [ht]

end Kasumi.Impact.Port
#print axioms Kasumi.Impact.Port.profile_d
#print axioms Kasumi.Impact.Port.up
#print axioms Kasumi.Impact.Port.down
#print axioms Kasumi.Impact.Port.at_peak
#print axioms Kasumi.Impact.Port.worst_spatial
#print axioms Kasumi.Impact.Port.peak_exact
#print axioms Kasumi.Impact.Port.worst_large
