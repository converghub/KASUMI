import CoupledSeams

/-! An exact sheared ideal-gas shock. The incident normal Mach number
is any M above one, independent of both the observer and the positive
transverse sound-speed profile. The smooth branches are continued up
to the moving plane. F is a passive deformation label in this gas. -/
noncomputable section
namespace Kasumi.Coupled.Crossing
open Finset
open NormalTrace (State)

structure Profile where
  u : ℝ → ℝ
  smooth : ContDiff ℝ 2 u
  pos : ∀ y, 0 < u y

structure Params where
  γ : ℝ
  M : ℝ
  exponent : 1 < γ
  incident : 1 < M

structure Side where
  m : ℝ
  a : ℝ
  p : ℝ
  density : 0 < m
  pressure : 0 < p

def ν : Vec := ![1,0,0]
def density (f : Profile) (s : Side) (z : X) := s.m / (f.u (z 2))^2
def speed (f : Profile) (s : Side) (D : ℝ) (z : X) := s.a * f.u (z 2) + D
def slope (f : Profile) (s : Side) (z : X) := s.a * deriv f.u (z 2)
def temp (f : Profile) (p : Params) (s : Side) (z : X) :=
  s.p / ((p.γ-1) * density f s z)

def branch (f : Profile) (p : Params) (s : Side) (D : ℝ) : Body where
  ρ := density f s
  p := fun _ => s.p
  e := temp f p s
  θ := temp f p s
  v := fun z i => speed f s D z * ν i
  q := fun _ _ => 0
  F := fun z => shearMap (z 0 * slope f s z)
  μ := fun _ => 0
  ζ := fun _ => 0
  solid := false
  W := fun _ => 0
  P := fun _ _ _ => 0

variable (f : Profile) (p : Params) (s : Side) (D : ℝ) (z : X)

theorem rho_pos : 0 < density f s z := div_pos s.density (pow_pos (f.pos _) _)
theorem temp_pos : 0 < (branch f p s D).θ z :=
  div_pos s.pressure (mul_pos (sub_pos.mpr p.exponent) (rho_pos f s z))

theorem fluid_stress (i j : Axis) :
    stress (branch f p s D) z i j = if i = j then -s.p else 0 := by
  simp [stress,branch,elastic]

theorem speed_diff : DifferentiableAt ℝ (speed f s D) z :=
  (((f.smooth.differentiable (by norm_num) _).comp z
    (differentiableAt_apply (2 : Slot) z)).const_mul s.a).add_const D

theorem slope_diff : DifferentiableAt ℝ (slope f s) z := by
  have d : ContDiff ℝ 1 (deriv f.u) := (contDiff_succ_iff_deriv (n := 1)).mp f.smooth |>.2.2
  exact ((d.differentiable le_rfl _).comp z
    (differentiableAt_apply (2 : Slot) z)).const_mul s.a

theorem gradient (i j : Axis) :
    grad (branch f p s D) z i j = slope f s z * shearGrad i j := by
  have h : DifferentiableAt ℝ (fun x => (branch f p s D).v x i) z :=
    (speed_diff f s D z).mul_const (ν i)
  have a := (along h j.succ)
  have b : HasDerivAt (fun t => (ray j.succ z t) 2) (basis j.succ 2) 0 := by
    simpa [ray] using ((hasDerivAt_id' (0:ℝ)).mul_const (basis j.succ 2)).const_add (z 2)
  have c := ((f.smooth.differentiable (by norm_num) _).hasDerivAt.comp 0 b)
  have d := (((c.const_mul s.a).add_const D).mul_const (ν i))
  unfold grad
  rw [a.unique d,ray_zero]
  fin_cases i <;> fin_cases j <;> simp +decide [slope,shearGrad,ν,basis,Pi.single_apply]

theorem divide {a : Scalar} (c : ℝ) (h : DifferentiableAt ℝ a z) (nz : a z ≠ 0) :
    DifferentiableAt ℝ (fun y => c / a y) z := by
  simp only [div_eq_mul_inv]
  exact (h.inv nz).const_mul c

theorem regular : Regular (branch f p s D) z := by
  let b := branch f p s D
  have w : DifferentiableAt ℝ (fun x : X => f.u (x 2)) z :=
    (f.smooth.differentiable (by norm_num) _).comp z (differentiableAt_apply _ z)
  have den : DifferentiableAt ℝ b.ρ z := by
    change DifferentiableAt ℝ (fun x : X => s.m / (f.u (x 2))^2) z
    apply divide z _ (w.pow 2)
    exact (pow_pos (f.pos (z 2)) 2).ne'
  have vel (i : Axis) : DifferentiableAt ℝ (fun x => b.v x i) z :=
    (speed_diff f s D z).mul_const (ν i)
  have de (i j : Axis) : DifferentiableAt ℝ (fun x => b.F x i j) z :=
    (((differentiableAt_apply (0 : Slot) z).mul (slope_diff f s z)).mul_const
      (shearGrad i j)).const_add (eye i j)
  have adv (k : Slot) : DifferentiableAt ℝ (mass b k) z := by
    refine den.mul ?_
    cases k using Fin.cases with
    | zero => exact differentiableAt_const _
    | succ j => exact vel j
  have tr (i : Axis) (k : Slot) : DifferentiableAt ℝ (traction b i k) z := by
    cases k using Fin.cases with
    | zero => exact differentiableAt_const _
    | succ j =>
      change DifferentiableAt ℝ (fun x => stress (branch f p s D) x i j) z
      simp only [fluid_stress]
      exact differentiableAt_const (𝕜 := ℝ) (x := z) _
  have mom (i : Axis) (k : Slot) : DifferentiableAt ℝ (momentum b i k) z :=
    ((adv k).mul (vel i)).sub (tr i k)
  have e : DifferentiableAt ℝ b.e z :=
    divide z _ (den.const_mul (p.γ-1))
      (mul_pos (sub_pos.mpr p.exponent) (rho_pos f s z)).ne'
  have u (k : Slot) : DifferentiableAt ℝ (thermal b k) z := by
    have q : (fun x => Fin.cases 0 (b.q x) k : X → ℝ) = fun _ => 0 := by
      cases k using Fin.cases <;> rfl
    unfold thermal
    refine ((adv k).mul e).add ?_
    rw [q]
    exact differentiableAt_const _
  have kin : DifferentiableAt ℝ (kinetic b) z :=
    by
      unfold kinetic
      simp only [div_eq_mul_inv]
      exact (DifferentiableAt.sum (u := univ) fun i _ => (vel i).pow 2).mul_const _
  refine ⟨potential_zero,vel,de,adv,mom,u,fun k => ?_⟩
  exact ((u k).add ((adv k).mul ((differentiableAt_const (0 : ℝ)).sub kin))).add
    (DifferentiableAt.sum (u := univ) fun i _ => (mom i k).mul (vel i))

theorem unchanged {a : Scalar} {k : Slot} (h : DifferentiableAt ℝ a z)
    (hs : ∀ t, a (ray k z t) = a z) : dx k a z = 0 := by
  have e := along h k
  simp only [hs] at e
  exact e.unique (hasDerivAt_const _ _)

theorem frozen {C : Current} (h : ∀ k, DifferentiableAt ℝ (C k) z)
    (hs : ∀ k t, C k (ray k z t) = C k z) : divergence C z = 0 :=
  sum_eq_zero (fun k _ => unchanged z (h k) (hs k))

theorem kinematics (i j : Axis) :
    advect (branch f p s D) z i j = density f s z * stretch (grad (branch f p s D) z)
      ((branch f p s D).F z) i j := by
  have ht : dF (branch f p s D) 0 z i j = slope f s z * shearGrad i j := by
    have a := along ((regular f p s D z).deform i j) 0
    have b := (((hasDerivAt_id' (0 : ℝ)).const_add (z 0)).mul_const
      (slope f s z)).mul_const (shearGrad i j)
    apply a.unique
    simpa +decide [slope,branch,shearMap,ray,basis,Pi.single_apply] using b.const_add (eye i j)
  have hx : dF (branch f p s D) 1 z i j = 0 := by
    apply unchanged z ((regular f p s D z).deform i j)
    intro t
    simp +decide [branch,slope,ray,basis,Pi.single_apply]
  have stretchEq : stretch (grad (branch f p s D) z) ((branch f p s D).F z) i j =
      slope f s z * shearGrad i j := by
    simp only [stretch,gradient]
    fin_cases i <;> fin_cases j <;>
      simp +decide [shearGrad,branch,shearMap,eye,Fin.sum_univ_three]
  rw [stretchEq,advect,Fin.sum_univ_four,ht,hx]
  have zero2 : mass (branch f p s D) 2 z = 0 := by
    change density f s z * (speed f s D z * 0) = 0
    ring
  have zero3 : mass (branch f p s D) 3 z = 0 := by
    change density f s z * (speed f s D z * 0) = 0
    ring
  rw [zero2,zero3]
  simp [mass,branch]

theorem components (t : ℝ) (v : Vec) (k : Slot) :
    (Fin.cases t v k : ℝ) = ![t,v 0,v 1,v 2] k := by
  fin_cases k <;> rfl

theorem equations : Equations (branch f p s D) z 0 0 := by
  have h := regular f p s D z
  refine ⟨h,rho_pos f s z,le_rfl,le_rfl,frozen z h.m ?_,fun i => ?_,frozen z h.e ?_,
    kinematics f p s D z⟩
  · intro k t
    simp only [mass,components]
    fin_cases k <;> simp +decide [branch,speed,density,ray,basis,ν,Pi.single_apply]
  · simp only [Pi.zero_apply,neg_zero]
    apply frozen z (h.p i)
    intro k t
    simp only [momentum,traction,mass,components,fluid_stress]
    fin_cases k <;>
      simp +decide [branch,speed,density,
        ray,basis,ν,Pi.single_apply]
  · intro k t
    simp only [total,thermal,momentum,traction,mass,components,fluid_stress]
    fin_cases k <;>
      simp +decide [branch,speed,density,
        temp,kinetic,ray,basis,ν,Pi.single_apply,Fin.sum_univ_three]

def gas : StiffPhase.EOS := ⟨p.γ,0,0,1,p.exponent,le_rfl,one_pos⟩
def up : Side := ⟨1,p.M,1/p.γ,one_pos,one_div_pos.mpr (zero_lt_one.trans p.exponent)⟩
def down : Side :=
  ⟨(p.γ+1)*p.M^2 / ((p.γ-1)*p.M^2+2),((p.γ-1)*p.M^2+2)/((p.γ+1)*p.M),
   1/p.γ + 2*(p.M^2-1)/(p.γ+1),by
     have a := zero_lt_one.trans p.incident
     have b := sub_pos.mpr p.exponent
     have c := zero_lt_one.trans p.exponent
     positivity,by
     have c := zero_lt_one.trans p.exponent
     have a : 0 < p.M^2-1 := by nlinarith [p.incident]
     positivity⟩

def base : State Axis := ⟨density f s z,s.p,fun i => (s.a*f.u (z 2))*ν i,rho_pos f s z,s.pressure⟩
def shift (D : ℝ) : Vec := fun i => D * ν i
def moving := FrontHeat.boost (shift D) (base f s z)

theorem gas_branch :
    Seam.Gas (gas p) (branch f p s D) z (moving f s D z) := by
  refine ⟨rfl,rfl,?_,?_,?_,rfl,fluid_stress f p s D z,rfl⟩
  · funext i
    simp [branch,speed,moving,base,shift,FrontHeat.boost,add_mul]
  · simp [branch,FrontHeat.p,gas,moving,base,FrontHeat.boost]
  · have a := sub_pos.mpr p.exponent
    have b := rho_pos f s z
    simp [branch,temp,FrontHeat.U,gas,moving,base,FrontHeat.boost]
    field_simp; ring

theorem shift_rate : FrontHeat.speed ν (shift D) 0 = D := by
  simp [FrontHeat.speed,shift,ν,Fin.sum_univ_three]

theorem pressure_jump : (up p).p < (down p).p := by
  have a : 0 < p.M^2-1 := by nlinarith [p.incident]
  have b := zero_lt_one.trans p.exponent
  change 1/p.γ < 1/p.γ + 2*(p.M^2-1)/(p.γ+1)
  exact lt_add_of_pos_right _ (by positivity)

theorem normal_speed : NormalTrace.u ν (base f s z) = s.a*f.u (z 2) := by
  simp [NormalTrace.u,base,ν,Fin.sum_univ_three]

theorem normal_mass : NormalTrace.j ν 0 (base f s z) = s.m*s.a/f.u (z 2) := by
  rw [NormalTrace.j,normal_speed]
  have a := f.pos (z 2)
  simp only [base,density,sub_zero]
  field_simp; ring

theorem mass_coeff : (down p).m*(down p).a = p.M := by
  have a := zero_lt_one.trans p.incident
  have b := sub_pos.mpr p.exponent
  have c := zero_lt_one.trans p.exponent
  simp only [down]
  field_simp; ring

theorem impulse_coeff : p.M*(up p).a + (up p).p = p.M*(down p).a + (down p).p := by
  have a := zero_lt_one.trans p.incident
  have c := zero_lt_one.trans p.exponent
  simp only [up,down]
  field_simp
  ring

def power (p : Params) (s : Side) := s.a*(s.p/(p.γ-1) + p.M*s.a/2 + s.p)

theorem power_coeff : power p (up p) = power p (down p) := by
  have a := zero_lt_one.trans p.incident
  have b := sub_pos.mpr p.exponent
  have c := zero_lt_one.trans p.exponent
  simp only [power,up,down]
  field_simp
  ring

theorem normal_energy (hm : s.m*s.a = p.M) :
    FrontHeat.E (gas p) (base f s z) = s.p/(p.γ-1) + p.M*s.a/2 := by
  rw [←hm]
  simp [FrontHeat.E,FrontHeat.U,base,ν,density,gas,Fin.sum_univ_three]
  have a := f.pos (z 2)
  field_simp
  ring

theorem stationary :
    FrontHeat.Oriented (gas p) ν 0 (base f (up p) z) (base f (down p) z) := by
  have a := f.pos (z 2)
  have m := zero_lt_one.trans p.incident
  have hl : (up p).m*(up p).a = p.M := one_mul _
  have hr := mass_coeff p
  left
  refine ⟨⟨?_,fun i => ?_,?_⟩,by simp [ν,Fin.sum_univ_three],
    Or.inl ⟨pressure_jump p,?_⟩⟩
  · rw [normal_mass,normal_mass,hl,hr]
  · rw [normal_mass,normal_mass,hl,hr]
    simp only [FrontHeat.p,base,gas,sub_zero]
    have e (t : Side) : p.M / f.u (z 2) * (t.a * f.u (z 2) * ν i) + t.p * ν i =
        (p.M*t.a + t.p)*ν i := by
      field_simp
      ring
    rw [e,e,impulse_coeff]
  · rw [normal_energy f p _ z hl,normal_energy f p _ z hr,normal_speed,normal_speed]
    simp only [FrontHeat.p,base,gas,sub_zero]
    have eq := congrArg (fun x => x * f.u (z 2)) (power_coeff p)
    unfold power at eq
    linarith only [eq]
  · rw [normal_mass,hl]
    exact div_pos m a

theorem oriented :
    FrontHeat.Oriented (gas p) ν D (moving f (up p) D z) (moving f (down p) D z) := by
  have h := (FrontHeat.boosted (stationary f p z) (shift D)).1
  rw [shift_rate] at h
  exact h

def work := FrontHeat.revBoth (gas p) ν D (moving f (up p) D z) (moving f (down p) D z)
def heat := FrontHeat.shockBoth (gas p) ν D (moving f (up p) D z) (moving f (down p) D z)

theorem joint : Seam.Joint (branch f p (up p) D) (branch f p (down p) D) z ν D
    (work f p D z) (heat f p D z) 0 :=
  Seam.Joint.front (gas_branch f p _ D z) (gas_branch f p _ D z) (oriented f p D z)

theorem heat_pos : 0 < heat f p D z :=
  (FrontHeat.strictBoth (oriented f p D z)).mpr (pressure_jump p).ne

/-- The specific isentropic increment and irreversible excess both scale
with the square of the transverse sound speed. Their fluxes scale linearly. -/
def reversibleFactor :=
  p.M * ((up p).p * Real.exp (p.γ * Real.log (down p).m) / (down p).m - (up p).p) / (p.γ-1)
def heatFactor :=
  ((down p).a*(down p).p - (up p).a*(up p).p) / (p.γ-1) - reversibleFactor p

theorem work_formula : work f p D z = reversibleFactor p * f.u (z 2) := by
  have h := (FrontHeat.boosted (stationary f p z) (shift D)).2.2.2.1
  rw [shift_rate] at h
  have pl : (base f (up p) z).p ≤ (base f (down p) z).p := (pressure_jump p).le
  unfold work moving
  rw [h,FrontHeat.revBoth,if_pos pl,FrontHeat.rev,normal_mass]
  have a := f.pos (z 2)
  have b := (down p).density
  have c := (up p).pressure
  have d := sub_pos.mpr p.exponent
  have e : Real.log (up p).p - p.γ * Real.log (density f (up p) z) +
      p.γ * Real.log (density f (down p) z) =
      Real.log (up p).p + p.γ * Real.log (down p).m := by
    have ha := (pow_pos a 2).ne'
    unfold density
    rw [Real.log_div (up p).density.ne' ha, Real.log_div b.ne' ha,
      show (up p).m = 1 from rfl, Real.log_one]
    ring
  simp only [StiffPhase.reversible,StiffPhase.lift,StiffPhase.e,HeatSplit.lift,
    HeatSplit.e,Jump.Gas.s,NormalTrace.localState,base,gas,zero_div,add_zero,e,
    Real.exp_add,Real.exp_log c]
  unfold density reversibleFactor
  rw [show (up p).m = 1 from rfl,show (up p).a = p.M from rfl]
  field_simp
  ring

theorem flux_formula : FrontHeat.flux (gas p) ν D (moving f s D z) =
    s.a * s.p / (p.γ-1) * f.u (z 2) := by
  have h := FrontHeat.rest_shift ν (shift D) 0 (base f s z)
  rw [shift_rate,normal_speed] at h
  unfold moving FrontHeat.flux
  rw [h]
  simp [FrontHeat.U,gas,FrontHeat.boost,base,div_eq_mul_inv]
  ring

theorem heat_formula : heat f p D z = heatFactor p * f.u (z 2) := by
  have h : FrontHeat.flux (gas p) ν D (moving f (down p) D z) -
      FrontHeat.flux (gas p) ν D (moving f (up p) D z) = work f p D z + heat f p D z :=
    (FrontHeat.splitBoth (oriented f p D z)).1
  rw [flux_formula,flux_formula,work_formula] at h
  unfold heatFactor
  rw [sub_mul,sub_div,sub_mul]
  exact by linarith only [h]

theorem work_continuous : Continuous (work f p D) := by
  simp_rw [show work f p D = fun z => reversibleFactor p * f.u (z 2) from
    funext (work_formula f p D)]
  exact continuous_const.mul (f.smooth.continuous.comp (continuous_apply _))

theorem heat_continuous : Continuous (heat f p D) := by
  simp_rw [show heat f p D = fun z => heatFactor p * f.u (z 2) from
    funext (heat_formula f p D)]
  exact continuous_const.mul (f.smooth.continuous.comp (continuous_apply _))

theorem factor_pos : 0 < heatFactor p := by
  let flat : Profile := ⟨fun _ => 1,contDiff_const,fun _ => one_pos⟩
  have e := heat_pos flat p 0 0
  rw [heat_formula] at e
  simpa only [flat,mul_one] using e

theorem recover_sound : heat f p D z / heatFactor p = f.u (z 2) := by
  rw [heat_formula,mul_div_cancel_left₀ _ (factor_pos p).ne']

def curlZ (b : Body) (x : X) := grad b x 1 0 - grad b x 0 1

theorem curl_formula : curlZ (branch f p s D) z = -s.a * deriv f.u (z 2) := by
  simp +decide [curlZ,gradient,slope,shearGrad]

theorem compression : 1 < (down p).m := by
  have b := sub_pos.mpr p.exponent
  have a := zero_lt_one.trans p.incident
  simp only [down]
  rw [one_lt_div (by positivity)]
  nlinarith [p.incident]

theorem vorticity : curlZ (branch f p (up p) D) z =
    (down p).m * curlZ (branch f p (down p) D) z := by
  rw [curl_formula,curl_formula,←mul_assoc,mul_neg,mass_coeff]
  rfl

theorem strict_vorticity (h : deriv f.u (z 2) ≠ 0) :
    |curlZ (branch f p (down p) D) z| < |curlZ (branch f p (up p) D) z| := by
  have a := zero_lt_one.trans p.incident
  have b := sub_pos.mpr p.exponent
  have c := zero_lt_one.trans p.exponent
  have d : 0 < (down p).a := by simp only [down]; positivity
  rw [vorticity,abs_mul,abs_of_pos (down p).density]
  have e : 0 < |curlZ (branch f p (down p) D) z| := by
    rw [curl_formula]
    exact abs_pos.mpr (mul_ne_zero (neg_ne_zero.mpr d.ne') h)
  exact lt_mul_of_one_lt_left e (compression p)

theorem heat_gradient : dx 2 (heat f p D) z = heatFactor p * deriv f.u (z 2) := by
  have h : heat f p D = fun x => heatFactor p * f.u (x 2) := funext (heat_formula f p D)
  have d : DifferentiableAt ℝ (heat f p D) z := by
    rw [h]
    exact ((f.smooth.differentiable (by norm_num) _).comp z
      (differentiableAt_apply (2 : Slot) z)).const_mul _
  have a := along d 2
  have b : HasDerivAt (fun t => (ray 2 z t) 2) 1 0 := by
    simpa [ray,basis] using (hasDerivAt_id' (0:ℝ)).const_add (z 2)
  have c := ((f.smooth.differentiable (by norm_num) _).hasDerivAt.comp 0 b)
  rw [h] at a
  rw [h,a.unique (c.const_mul (heatFactor p)),ray_zero,mul_one]

/-- Once the two gas parameters are known, the tangential derivative of
shock heating recovers the third vorticity component on either side. -/
theorem recover_vorticity :
    curlZ (branch f p s D) z = -s.a * (dx 2 (heat f p D) z / heatFactor p) := by
  rw [heat_gradient,mul_div_cancel_left₀ _ (factor_pos p).ne',curl_formula]

theorem normal_mach :
    (NormalTrace.u ν (moving f (up p) D z) - D) /
        Real.sqrt ((gas p).γ * (up p).p / density f (up p) z) = p.M := by
  have h := FrontHeat.rest_shift ν (shift D) 0 (base f (up p) z)
  rw [shift_rate,normal_speed] at h
  have a := f.pos (z 2)
  have c := zero_lt_one.trans p.exponent
  unfold moving
  rw [h]
  simp only [gas,up,density,sub_zero]
  rw [mul_one_div_cancel c.ne',one_div_one_div,Real.sqrt_sq a.le,mul_div_cancel_right₀ _ a.ne']

theorem laboratory {M : ℝ} (hm : 0 ≤ M) :
    FrontHeat.mach (gas p) (moving f (up p) ((M-p.M)*f.u (z 2)) z) = M := by
  simp [FrontHeat.mach,moving,base,shift,FrontHeat.boost,ν,Fin.sum_univ_three,gas,up,density]
  have a := f.pos (z 2)
  have c := zero_lt_one.trans p.exponent
  rw [←Real.sqrt_sq hm]
  congr 1
  rw [Real.sqrt_sq hm]
  field_simp
  ring

def pair : Params := ⟨2,2,by norm_num,by norm_num⟩

theorem sample :
    (up pair).p = 1/2 ∧ (up pair).a = 2 ∧ (down pair).p = 5/2 ∧
    (down pair).a = 1 ∧ (down pair).m = 2 ∧
    curlZ (branch f pair (up pair) D) z = 2 * curlZ (branch f pair (down pair) D) z := by
  rw [vorticity]
  norm_num [pair,up,down]

theorem zero_work : reversible (branch f p s D) z = 0 := by
  simp only [reversible,trace,gradient]
  simp +decide [Fin.sum_univ_three,shearGrad]

theorem zero_loss : viscosity (branch f p s D) z = 0 := by
  simp [viscosity,diss,branch]

/-! Failure of stable differentiation within the exact solution class.
The perturbation can vanish at any finite set of transverse stations,
have small amplitude everywhere, and realize any slope at the target. -/
def flat : Profile := ⟨fun _ => 1,contDiff_const,fun _ => one_pos⟩
def roots (S : Finset ℝ) (x : ℝ) := ∏ y ∈ S, (x-y)

theorem roots_smooth (S : Finset ℝ) : ContDiff ℝ 2 (roots S) := by
  induction S using Finset.induction_on with
  | empty =>
    unfold roots
    simp only [prod_empty]
    exact contDiff_const
  | @insert a S h ih =>
    have e : roots (insert a S) = fun x => (x-a) * roots S x := by
      funext x
      exact prod_insert h
    rw [e]
    exact (contDiff_id.sub contDiff_const).mul ih

def signal (S : Finset ℝ) (y k x : ℝ) := k * (x-y) * roots (S.erase y) x
def bump (S : Finset ℝ) (y k x : ℝ) := signal S y k x / (1+(signal S y k x)^2)

theorem bump_smooth (S : Finset ℝ) (y k : ℝ) : ContDiff ℝ 2 (bump S y k) := by
  have h : ContDiff ℝ 2 (signal S y k) :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).mul (roots_smooth _)
  exact h.div (contDiff_const.add (h.pow 2)) (fun _ => by dsimp; positivity)

theorem bump_small (S : Finset ℝ) (y k x : ℝ) : |bump S y k x| < 1 := by
  unfold bump
  have pos : 0 < 1+(signal S y k x)^2 := by positivity
  rw [abs_div,abs_of_pos pos,div_lt_one pos,abs_lt]
  constructor <;> nlinarith [sq_nonneg (signal S y k x + 1/2),sq_nonneg (signal S y k x - 1/2)]

theorem bump_zero (S : Finset ℝ) (y k x : ℝ) (h : x ∈ insert y S) : bump S y k x = 0 := by
  by_cases he : x = y
  · simp [bump,signal,he]
  have hx : x ∈ S.erase y := mem_erase.mpr ⟨he,(mem_insert.mp h).resolve_left he⟩
  have h0 : roots (S.erase y) x = 0 := prod_eq_zero hx (sub_self x)
  simp [bump,signal,h0]

theorem bump_slope (S : Finset ℝ) (y k : ℝ) :
    HasDerivAt (bump S y k) (k * roots (S.erase y) y) y := by
  have h := (((hasDerivAt_id' y).sub_const y).const_mul k).mul
    (((roots_smooth (S.erase y)).differentiable (by norm_num) y).hasDerivAt)
  apply (h.div ((h.pow 2).const_add 1) (by simp)).congr_deriv
  simp

theorem arbitrary_slope (S : Finset ℝ) (y w ε : ℝ) (h : 0 < ε) :
    ∃ g : Profile, deriv g.u y = w ∧ (∀ x ∈ insert y S, g.u x = 1) ∧
      ∀ x, |g.u x - 1| < ε := by
  let a := min 1 ε
  have pa : 0 < a := lt_min one_pos h
  have nz : roots (S.erase y) y ≠ 0 :=
    prod_ne_zero_iff.mpr (fun _ hx => sub_ne_zero.mpr (mem_erase.mp hx).1.symm)
  let k := w / (a * roots (S.erase y) y)
  let v := fun x => 1 + a * bump S y k x
  have small (x : ℝ) : |v x - 1| < a := by
    rw [show v x - 1 = a * bump S y k x from add_sub_cancel_left _ _,abs_mul,abs_of_pos pa]
    exact mul_lt_of_lt_one_right pa (bump_small _ _ _ _)
  have pos (x : ℝ) : 0 < v x := by
    have t := (abs_lt.mp (small x)).1
    have le : a ≤ 1 := min_le_left _ _
    linarith only [t,le]
  have der : HasDerivAt v w y := by
    apply (((bump_slope S y k).const_mul a).const_add 1).congr_deriv
    unfold k
    field_simp
    ring
  exact ⟨⟨v,contDiff_const.add (contDiff_const.mul (bump_smooth _ _ _)),pos⟩,der.deriv,
    fun x hx => by change v x = 1; simp [v,bump_zero S y k x hx],
    fun x => (small x).trans_le (min_le_right _ _)⟩

/-- Even exact heat at finitely many stations and a uniformly accurate
image everywhere do not give any finite pointwise vorticity bound. -/
theorem instability (S : Finset ℝ) (y ω ε : ℝ) (h : 0 < ε) :
    ∃ g : Profile, (∀ x : X, x 2 = y → curlZ (branch g p (up p) D) x = ω) ∧
      (∀ x : X, x 2 ∈ insert y S → heat g p D x = heat flat p D x) ∧
      ∀ x, |heat g p D x - heat flat p D x| < ε := by
  have a := factor_pos p
  obtain ⟨g,hd,hs,he⟩ := arbitrary_slope S y (ω / -p.M) (ε / heatFactor p) (div_pos h a)
  refine ⟨g,fun x hx => ?_,fun x hx => ?_,fun x => ?_⟩
  · rw [curl_formula,hx,hd,show (up p).a = p.M from rfl]
    exact mul_div_cancel₀ _ (neg_ne_zero.mpr (zero_lt_one.trans p.incident).ne')
  · rw [heat_formula,heat_formula,hs _ hx]
    rfl
  · rw [heat_formula,heat_formula,←mul_sub,abs_mul,abs_of_pos a]
    exact (lt_div_iff₀' a).mp (he (x 2))

end Kasumi.Coupled.Crossing
#print axioms Kasumi.Coupled.Crossing.rho_pos
#print axioms Kasumi.Coupled.Crossing.temp_pos
#print axioms Kasumi.Coupled.Crossing.fluid_stress
#print axioms Kasumi.Coupled.Crossing.speed_diff
#print axioms Kasumi.Coupled.Crossing.slope_diff
#print axioms Kasumi.Coupled.Crossing.gradient
#print axioms Kasumi.Coupled.Crossing.divide
#print axioms Kasumi.Coupled.Crossing.regular
#print axioms Kasumi.Coupled.Crossing.unchanged
#print axioms Kasumi.Coupled.Crossing.frozen
#print axioms Kasumi.Coupled.Crossing.kinematics
#print axioms Kasumi.Coupled.Crossing.components
#print axioms Kasumi.Coupled.Crossing.equations
#print axioms Kasumi.Coupled.Crossing.gas_branch
#print axioms Kasumi.Coupled.Crossing.shift_rate
#print axioms Kasumi.Coupled.Crossing.pressure_jump
#print axioms Kasumi.Coupled.Crossing.normal_speed
#print axioms Kasumi.Coupled.Crossing.normal_mass
#print axioms Kasumi.Coupled.Crossing.mass_coeff
#print axioms Kasumi.Coupled.Crossing.impulse_coeff
#print axioms Kasumi.Coupled.Crossing.power_coeff
#print axioms Kasumi.Coupled.Crossing.normal_energy
#print axioms Kasumi.Coupled.Crossing.stationary
#print axioms Kasumi.Coupled.Crossing.oriented
#print axioms Kasumi.Coupled.Crossing.joint
#print axioms Kasumi.Coupled.Crossing.heat_pos
#print axioms Kasumi.Coupled.Crossing.work_formula
#print axioms Kasumi.Coupled.Crossing.flux_formula
#print axioms Kasumi.Coupled.Crossing.heat_formula
#print axioms Kasumi.Coupled.Crossing.work_continuous
#print axioms Kasumi.Coupled.Crossing.heat_continuous
#print axioms Kasumi.Coupled.Crossing.factor_pos
#print axioms Kasumi.Coupled.Crossing.recover_sound
#print axioms Kasumi.Coupled.Crossing.curl_formula
#print axioms Kasumi.Coupled.Crossing.compression
#print axioms Kasumi.Coupled.Crossing.vorticity
#print axioms Kasumi.Coupled.Crossing.strict_vorticity
#print axioms Kasumi.Coupled.Crossing.heat_gradient
#print axioms Kasumi.Coupled.Crossing.recover_vorticity
#print axioms Kasumi.Coupled.Crossing.normal_mach
#print axioms Kasumi.Coupled.Crossing.laboratory
#print axioms Kasumi.Coupled.Crossing.sample
#print axioms Kasumi.Coupled.Crossing.zero_work
#print axioms Kasumi.Coupled.Crossing.zero_loss
#print axioms Kasumi.Coupled.Crossing.roots_smooth
#print axioms Kasumi.Coupled.Crossing.bump_smooth
#print axioms Kasumi.Coupled.Crossing.bump_small
#print axioms Kasumi.Coupled.Crossing.bump_zero
#print axioms Kasumi.Coupled.Crossing.bump_slope
#print axioms Kasumi.Coupled.Crossing.arbitrary_slope
#print axioms Kasumi.Coupled.Crossing.instability
