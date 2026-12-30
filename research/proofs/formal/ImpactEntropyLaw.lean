import ImpactTest

/-! Physical specific entropy, with the effective pressure of each stiffened
fluid. The reflected layer and the entire expanding fan agree with the
incident post-shock entropy whenever the load produces a release. -/
noncomputable section
namespace Kasumi.Impact
open Coupled Wedge

def specific (g : StiffPhase.EOS) (B : Body) (z : X) : ℝ :=
  g.cv * (Real.log (B.p z + g.pInf) - g.γ * Real.log (B.ρ z))

namespace Fluid
variable (a : Fluid) {d : ℝ}

def entropy := a.g.cv * (Real.log a.P - a.g.γ * Real.log a.ρ)
def production (d : ℝ) := a.Z d * a.g.cv * a.σ d

theorem entropy_branch (u : ℝ) (f : Scalar) (z : X) :
    specific a.g (Pulse.branch a u f) z = a.entropy := by
  change a.g.cv * (Real.log (a.P - a.g.pInf + a.g.pInf) - a.g.γ * Real.log a.ρ) = _
  rw [sub_add_cancel]
  rfl

theorem entropy_post (hd : 0 ≤ d) :
    (a.post d hd).entropy = a.entropy + a.g.cv * a.σ d := by
  rw [entropy,a.post_P hd]
  change a.g.cv * (Real.log (a.P + d) - a.g.γ * Real.log (a.ρ * a.r d)) = _
  rw [Real.log_mul a.density.ne' (a.r_pos hd).ne',entropy,σ,Jump.entropy,a.ratio hd,
    τ,Real.log_div (add_pos_of_pos_of_nonneg a.P_pos hd).ne' a.P_pos.ne']
  ring

theorem entropy_terminal (hd : -a.P < d) :
    (Fan.terminal a d hd).entropy = a.entropy := by
  have h := Fan.isentropic a 0 (Fan.C_pos a 0 hd le_rfl)
  obtain ⟨_,hr,hP⟩ := Fan.tail_values a 0 hd
  rw [hr,hP] at h
  rw [entropy,Fan.terminal_P]
  exact congrArg (a.g.cv * ·) h

theorem σ_zero : a.σ 0 = 0 := by
  rw [σ,τ,add_zero,div_self a.P_pos.ne',ShockEntropy.one a.g.exponent]

theorem production_pos (hd : 0 < d) : 0 < a.production d :=
  mul_pos (mul_pos (a.Z_pos hd.le) a.g.capacity) (a.σ_pos hd)

theorem production_zero : a.production 0 = 0 := by
  rw [production,a.σ_zero,mul_zero]

theorem production_nonneg (hd : 0 ≤ d) : 0 ≤ a.production d := by
  rcases hd.eq_or_lt with h|h
  · rw [←h,a.production_zero]
  exact (a.production_pos h).le

end Fluid

namespace Incident
variable (i : Incident) (b : Load)

def reflectEntropy := i.post.production (i.rise b)

theorem entropy_out :
    (i.out b).entropy = i.post.entropy + i.post.g.cv * i.post.σ (i.rise b) := by
  by_cases h : i.delta b < 0
  · rw [out,dif_pos h,Fluid.entropy_terminal,rise,max_eq_left h.le,i.post.σ_zero,
      mul_zero,add_zero]
  rw [out,dif_neg h,Fluid.entropy_post,rise,max_eq_right (le_of_not_gt h)]

theorem entropy_release (h : i.delta b ≤ 0) :
    (i.out b).entropy = i.post.entropy ∧ i.reflectEntropy b = 0 := by
  rw [i.entropy_out,reflectEntropy,rise,max_eq_left h,i.post.σ_zero,
    i.post.production_zero,mul_zero,add_zero]
  exact ⟨rfl,rfl⟩

theorem reflectEntropy_nonneg : 0 ≤ i.reflectEntropy b :=
  i.post.production_nonneg (le_max_left _ _)

theorem reflectEntropy_pos : 0 < i.reflectEntropy b ↔ i.Z < b.Z i.d := by
  rw [←not_le (b := i.Z),←i.release b,not_le,←sub_pos (a := i.star b)]
  change 0 < i.reflectEntropy b ↔ 0 < i.delta b
  rcases le_or_gt (i.delta b) 0 with h|h
  · rw [(i.entropy_release b h).2]
    exact iff_of_false (lt_irrefl _) (not_lt.mpr h)
  exact iff_of_true (i.post.production_pos (lt_max_of_lt_right h)) h

variable (f : ℝ → ℝ) (x t : ℝ)

theorem entropy_before (z : X) :
    specific i.a.g (i.before f x t) z = i.post.entropy :=
  i.post.entropy_branch _ _ _

theorem entropy_after (z : X) :
    specific i.a.g (i.after b f x t) z = (i.out b).entropy := by
  rw [←i.out_g b]
  exact (i.out b).entropy_branch _ _ _

theorem entropy_middle {z : X} (ht : t < z 0)
    (hz : z 1 ≤ Wedge.pos (path x t (i.tip b)) (z 0)) :
    specific i.a.g (i.middle b f x t) z = i.post.entropy := by
  by_cases h : i.delta b < 0
  · rw [tip,if_pos h,path_pos] at hz
    have hc := Fan.C_pos i.post i.v (i.range b) (s := Fan.xi x t z)
      ((div_le_iff₀ (sub_pos.mpr ht)).mpr (by linarith only [hz]))
    rw [middle,if_pos h]
    change i.post.g.cv * (Real.log (Fan.P i.post i.v (Fan.xi x t z) - i.post.g.pInf +
      i.post.g.pInf) - i.post.g.γ * Real.log (Fan.rho i.post i.v (Fan.xi x t z))) = _
    rw [sub_add_cancel,Fan.isentropic i.post i.v hc]
    rfl
  rw [middle,if_neg h,i.entropy_before]

/-- The two jumps for any function of the specific entropy. -/
def incidentRate (H : ℝ → ℝ) := i.Z * (H i.post.entropy - H i.a.entropy)
def reflectedRate (H : ℝ → ℝ) :=
  i.post.Z (i.rise b) * (H (i.out b).entropy - H i.post.entropy)

theorem identity_incident : i.incidentRate id = i.a.production i.d := by
  rw [incidentRate,id_eq,id_eq,post,Fluid.entropy_post,add_sub_cancel_left,
    Fluid.production,Z,mul_assoc]

theorem identity_reflected : i.reflectedRate b id = i.reflectEntropy b := by
  rw [reflectedRate,id_eq,id_eq,i.entropy_out,add_sub_cancel_left,reflectEntropy,
    Fluid.production,mul_assoc]

theorem reflectedRate_zero (H : ℝ → ℝ) (h : i.delta b ≤ 0) :
    i.reflectedRate b H = 0 := by
  rw [reflectedRate,(i.entropy_release b h).1,sub_self,mul_zero]

end Incident
end Kasumi.Impact
#print axioms Kasumi.Impact.Fluid.entropy_branch
#print axioms Kasumi.Impact.Fluid.entropy_post
#print axioms Kasumi.Impact.Fluid.entropy_terminal
#print axioms Kasumi.Impact.Fluid.σ_zero
#print axioms Kasumi.Impact.Fluid.production_pos
#print axioms Kasumi.Impact.Fluid.production_zero
#print axioms Kasumi.Impact.Fluid.production_nonneg
#print axioms Kasumi.Impact.Incident.entropy_out
#print axioms Kasumi.Impact.Incident.entropy_release
#print axioms Kasumi.Impact.Incident.reflectEntropy_nonneg
#print axioms Kasumi.Impact.Incident.reflectEntropy_pos
#print axioms Kasumi.Impact.Incident.entropy_before
#print axioms Kasumi.Impact.Incident.entropy_after
#print axioms Kasumi.Impact.Incident.entropy_middle
#print axioms Kasumi.Impact.Incident.identity_incident
#print axioms Kasumi.Impact.Incident.identity_reflected
#print axioms Kasumi.Impact.Incident.reflectedRate_zero
