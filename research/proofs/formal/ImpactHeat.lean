import ImpactShock

/-! Direction-independent heat from the compression front, measured per
area and time. H is the isentropic-reference defect at the downstream
density. The total thermal source includes signed reversible work. -/
noncomputable section
namespace Kasumi.Impact
open Coupled NormalTrace Real

variable (a : Fluid) {d : ℝ}

namespace Fluid

def τ (d : ℝ) := (a.P + d) / a.P
def σ (d : ℝ) := Jump.entropy a.g.γ (a.τ d)
def level (d : ℝ) := (a.P + d) / a.r d
def scale (d : ℝ) := a.s d * a.level d / (a.g.γ - 1)
def heat (d : ℝ) := a.scale d * (1 - exp (-a.σ d))
def input (d : ℝ) := (a.p + d/2) * a.v d
def work (d : ℝ) := a.input d - a.heat d

theorem τ_ge (hd : 0 ≤ d) : 1 ≤ a.τ d :=
  (one_le_div a.P_pos).mpr (le_add_of_nonneg_right hd)

theorem τ_gt (hd : 0 < d) : 1 < a.τ d :=
  (one_lt_div a.P_pos).mpr (lt_add_of_pos_right _ hd)

theorem ratio (hd : 0 ≤ d) : Jump.ratio a.g.γ (a.τ d) = a.r d := by
  have ha := a.P_pos
  have hx := sub_pos.mpr (a.K_gt hd)
  have hγ := sub_pos.mpr a.g.exponent
  have ht := zero_lt_one.trans_le (a.τ_ge hd)
  have hg := zero_lt_one.trans a.g.exponent
  unfold Jump.ratio Fluid.r
  rw [div_eq_div_iff (by positivity) hx.ne']
  unfold Fluid.τ Fluid.K Fluid.B Fluid.A
  field_simp
  ring

theorem σ_pos (hd : 0 < d) : 0 < a.σ d :=
  ShockEntropy.positive a.g.exponent (a.τ_gt hd)

theorem scale_pos (hd : 0 ≤ d) : 0 < a.scale d :=
  div_pos (mul_pos (a.s_pos hd) (div_pos (add_pos_of_pos_of_nonneg a.P_pos hd)
    (a.r_pos hd))) (sub_pos.mpr a.g.exponent)

theorem heat_pos (hd : 0 < d) : 0 < a.heat d :=
  mul_pos (a.scale_pos hd.le) (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (a.σ_pos hd))))

theorem heat_zero : a.heat 0 = 0 := by
  simp only [heat,σ,τ,add_zero,div_self a.P_pos.ne',ShockEntropy.one a.g.exponent,
    neg_zero,exp_zero,sub_self,mul_zero]

theorem entropy_ratio (hd : 0 ≤ d) :
    (a.P+d) * exp (-a.σ d) = a.P * a.r d ^ a.g.γ := by
  rw [σ,Jump.entropy,a.ratio hd,neg_sub,exp_sub,mul_comm a.g.γ,exp_log
    (zero_lt_one.trans_le (a.τ_ge hd)),←Real.rpow_def_of_pos (a.r_pos hd),τ]
  have h := a.P_pos
  have j := add_pos_of_pos_of_nonneg a.P_pos hd
  field_simp
  ring

theorem formula (hd : 0 ≤ d) :
    a.heat d = (a.s d - a.v d) * ((a.P + d) - a.P * a.r d ^ a.g.γ) / (a.g.γ - 1) := by
  unfold heat scale level
  rw [←a.entropy_ratio hd, show a.s d - a.v d = a.s d / a.r d from
    (eq_div_iff (a.r_pos hd).ne').mpr (by rw [mul_comm, a.mass hd])]
  have hr := a.r_pos hd
  have hg := sub_pos.mpr a.g.exponent
  field_simp
  ring

theorem source (hd : 0 ≤ d) :
    (a.s d-a.v d) * ((a.P+d)/(a.g.γ-1)+a.g.pInf) -
      a.s d * (a.P/(a.g.γ-1)+a.g.pInf) = a.input d := by
  have t := sub_pos.mpr a.g.exponent
  have g := a.work_identity hd
  unfold Fluid.K Fluid.A Fluid.B Fluid.P at g
  unfold Fluid.input Fluid.P
  apply mul_left_cancel₀ t.ne'
  rw [mul_sub,mul_left_comm (a.g.γ-1),mul_add,mul_div_cancel₀ _ t.ne',
    mul_left_comm (a.g.γ-1) (a.s d),mul_add (a.g.γ-1),mul_div_cancel₀ _ t.ne']
  linear_combination g

theorem defect_eq (hd : 0 ≤ d) (n : Vec) (u v w : ℝ) :
    let x := localState n (a.state u w)
    let y := localState n ((a.post d hd).state v w)
    StiffPhase.irreversible a.g x y (StiffPhase.generated a.g x y) =
      ((a.P+d) - a.P * a.r d ^ a.g.γ)/((a.g.γ-1) * (a.ρ*a.r d)) := by
  intro x y
  have hx : x.p = a.P := rfl
  have hy : y.p = a.P+d := a.post_P hd
  have hx' : x.ρ = a.ρ := rfl
  have hy' : y.ρ = a.ρ * a.r d := rfl
  have e : StiffPhase.generated a.g x y = a.g.cv * a.σ d := by
    rw [StiffPhase.generated,StiffPhase.ratioP,StiffPhase.effective,StiffPhase.effective,
      hx,hy]
    rfl
  have h := a.r_pos hd
  have l : x.s a.g.γ + a.g.γ * log y.ρ = log a.P + log (a.r d) * a.g.γ := by
    rw [Jump.Gas.s,hx,hx',hy',Real.log_mul a.density.ne' h.ne']
    ring
  have m : exp (x.s a.g.γ + a.σ d + a.g.γ * log y.ρ) = a.P + d := by
    rw [add_right_comm,l,σ,Jump.entropy,a.ratio hd,τ,log_div
      (add_pos_of_pos_of_nonneg a.P_pos hd).ne' a.P_pos.ne']
    ring_nf
    exact exp_log (add_pos_of_pos_of_nonneg a.P_pos hd)
  rw [StiffPhase.irreversible,StiffPhase.lift,StiffPhase.lift,e,
    mul_div_cancel_left₀ _ a.g.capacity.ne',zero_div,HeatSplit.lift,HeatSplit.lift,
    m,add_zero,l,exp_add,exp_log a.P_pos,←Real.rpow_def_of_pos h,hy']
  ring

theorem heat_eq (hd : 0 ≤ d) (n : Vec) (D u v w : ℝ)
    (hj : j n D (a.state u w) = a.Z d) :
    FrontHeat.shock a.g n D (a.state u w) ((a.post d hd).state v w) = a.heat d := by
  rw [FrontHeat.shock,hj,a.defect_eq hd,a.formula hd,←a.rho_s]
  have h : a.s d - a.v d = a.s d / a.r d :=
    (eq_div_iff (a.r_pos hd).ne').mpr (by rw [mul_comm, a.mass hd])
  rw [h]
  have hρ := a.density
  have hr := a.r_pos hd
  have hg := sub_pos.mpr a.g.exponent
  field_simp
  ring

theorem flux_eq (u w D : ℝ) :
    FrontHeat.flux a.g axis D (a.state u w) =
      (u-D)*(a.P/(a.g.γ-1)+a.g.pInf)+j axis D (a.state u w) * a.g.q := by
  rw [FrontHeat.flux,j,normal,FrontHeat.U]
  change (u-D)*(a.P/(a.g.γ-1)+a.g.pInf+a.ρ*a.g.q) = _ + a.ρ*(u-D)*a.g.q
  ring

end Fluid

end Kasumi.Impact
#print axioms Kasumi.Impact.Fluid.τ_ge
#print axioms Kasumi.Impact.Fluid.τ_gt
#print axioms Kasumi.Impact.Fluid.ratio
#print axioms Kasumi.Impact.Fluid.σ_pos
#print axioms Kasumi.Impact.Fluid.scale_pos
#print axioms Kasumi.Impact.Fluid.heat_pos
#print axioms Kasumi.Impact.Fluid.heat_zero
#print axioms Kasumi.Impact.Fluid.entropy_ratio
#print axioms Kasumi.Impact.Fluid.formula
#print axioms Kasumi.Impact.Fluid.source
#print axioms Kasumi.Impact.Fluid.defect_eq
#print axioms Kasumi.Impact.Fluid.heat_eq
#print axioms Kasumi.Impact.Fluid.flux_eq
