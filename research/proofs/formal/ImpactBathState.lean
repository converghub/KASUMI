import ImpactDissipation

/-! Shear and relative motion in a pair of superposed fluids. The
temperature varies across each strip while the specific internal energy
is fixed by the longitudinal state. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Finset

def baseTemp (a : Fluid) := (Pulse.branch a 0 0).θ 0

def factor (b : Bool) (z : X) := 3 - sign b * y b z - (y b z)^2 / 2

def shearEntry (d : Setup) : Mat := fun j l => if j = 2 ∧ l = 1 then d.α else 0

def wet (d : Setup) (a : Fluid) (u : ℝ) (b i : Bool) : Body where
  ρ := fun _ => a.ρ
  p := fun _ => a.p
  e := (Pulse.branch a u 0).e
  θ := fun z => baseTemp a * factor b z
  v := fun z => axial u (lateral d b i z)
  F := fun z j l => eye j l + (z 0 - d.start) * shearEntry d j l
  μ := fun _ => d.ν * a.ρ
  ζ := fun _ => 0
  q := fun z => ![0, a.ρ * fluidFlux d b z, 0]
  W := fun _ => 0
  P := fun _ _ _ => 0
  solid := false

def bath (d : Setup) (a : Fluid) (u : ℝ) (b : Bool) : Mixture Bool where
  phase := wet d a u b
  resistance := fun _ i j => if i = j then 0 else a.ρ / 2
  exchange := fun _ _ _ => 0

variable (d : Setup) (a : Fluid) (u : ℝ) (b i : Bool) (z : X)

theorem baseTemp_pos : 0 < baseTemp a :=
  Pulse.temperature a.g a.density a.P_pos 0 0 0

theorem y_smooth : ContDiff ℝ 1 (y b) :=
  (contDiff_apply ℝ ℝ (2 : Slot)).add contDiff_const

theorem drift_smooth : ContDiff ℝ 1 (fun x : X => drift d (x 0)) :=
  contDiff_const.mul (contDiff_const.sub (contDiff_apply ℝ ℝ (0 : Slot))).exp

theorem lateral_smooth : ContDiff ℝ 1 (lateral d b i) :=
  ((contDiff_const.mul (y_smooth b)).add contDiff_const).add
    (contDiff_const.mul (drift_smooth d))

theorem film_coord (k j : Slot) :
    HasDerivAt (fun t => ray k z t j) (basis k j) 0 := by
  simpa [ray] using ((hasDerivAt_id' (0 : ℝ)).mul_const (basis k j)).const_add (z j)

theorem lateral_dx (k : Slot) :
    dx k (lateral d b i) z = d.α * basis k 2 - sign i * drift d (z 0) * basis k 0 := by
  have h := along ((lateral_smooth d b i).differentiable le_rfl z) k
  have p := (((film_coord z k 2).add_const (if b then 0 else (-1 : ℝ))).const_mul
    d.α).add_const (sign b * d.V)
  have q := (((film_coord z k 0).const_sub d.start).exp.const_mul d.W).const_mul (sign i)
  rw [h.unique (p.add q),ray_zero]
  unfold drift
  ring

theorem wet_grad : grad (wet d a u b i) z = shearEntry d := by
  funext j l
  change grad (Pulse.body a.g a.ρ a.P u (lateral d b i)) z j l = _
  rw [Pulse.gradient,lateral_dx]
  fin_cases l <;> simp +decide [shearEntry,basis,Pi.single_apply]

theorem wet_volume : jac ((wet d a u b i).F z) = 1 := by
  simp +decide [jac,Matrix.det_fin_three,wet,eye,shearEntry]

theorem wet_stress (j l : Axis) : stress (wet d a u b i) z j l =
    (if j = l then -a.p else 0) + 2 * (d.ν * a.ρ) * sym (shearEntry d) j l := by
  rw [stress,wet_grad]
  simp [wet,elastic]

theorem wet_profile : Profile (wet d a u b i) a.ρ u a.p (lateral d b i) := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_,fun _ => rfl⟩
  intro x j
  rw [wet_stress]
  fin_cases j <;> simp +decide [sym,shearEntry,axis]

theorem wet_loss : viscosity (wet d a u b i) z = a.ρ * fluidRate d := by
  rw [viscosity,wet_grad]
  simp +decide [wet,diss,sym,shearEntry,Fin.sum_univ_three,fluidRate]
  ring

theorem wet_work : reversible (wet d a u b i) z = 0 := by
  rw [reversible,wet_grad]
  simp +decide [trace,shearEntry,Fin.sum_univ_three]

theorem wet_vel (j : Axis) : ContDiff ℝ 1 (fun x => (wet d a u b i).v x j) := by
  fin_cases j
  · exact contDiff_const (c := u)
  · exact contDiff_const (c := (0 : ℝ))
  · exact lateral_smooth d b i

theorem flux_smooth : ContDiff ℝ 1 (fluidFlux d b) :=
  ((contDiff_const.add ((drift_smooth d).pow 2)).mul (y_smooth b)).add contDiff_const

theorem wet_smooth (j : Channel) (k : Slot) :
    ContDiff ℝ 1 (j.flow (wet d a u b i) k) := by
  let B := wet d a u b i
  have hv := wet_vel d a u b i
  have hm (m : Slot) : ContDiff ℝ 1 (mass B m) := by
    cases m using Fin.cases with
    | zero => exact contDiff_const (c := a.ρ * 1)
    | succ l => exact (contDiff_const (c := a.ρ)).mul (hv l)
  have ht (r : Axis) : ContDiff ℝ 1 (traction B r k) := by
    cases k using Fin.cases with
    | zero => exact contDiff_const (c := (0 : ℝ))
    | succ l =>
      change ContDiff ℝ 1 (fun x => stress (wet d a u b i) x r l)
      simp only [wet_stress]
      exact contDiff_const
  have hp (r : Axis) : ContDiff ℝ 1 (momentum B r k) :=
    ((hm k).mul (hv r)).sub (ht r)
  have he : ContDiff ℝ 1 B.e := contDiff_const
  have hu : ContDiff ℝ 1 (thermal B k) := by
    refine ((hm k).mul he).add ?_
    fin_cases k
    · exact contDiff_const (c := (0 : ℝ))
    · exact contDiff_const (c := (0 : ℝ))
    · exact (contDiff_const (c := a.ρ)).mul (flux_smooth d b)
    · exact contDiff_const (c := (0 : ℝ))
  have hk : ContDiff ℝ 1 (kinetic B) :=
    (ContDiff.sum (s := univ) fun r _ => (hv r).pow 2).div_const _
  cases j with
  | density => exact hm k
  | impulse r => exact hp r
  | caloric => exact hu
  | energy =>
    exact (hu.add ((hm k).mul ((contDiff_const (c := (0 : ℝ))).sub hk))).add
      (ContDiff.sum (s := univ) fun r _ => (hp r).mul (hv r))

theorem wet_regular : Regular (wet d a u b i) z := by
  have h := wet_smooth d a u b i
  refine ⟨potential_zero,fun j => (wet_vel d a u b i j).differentiable le_rfl z,?_,
    fun k => (h .density k).differentiable le_rfl z,
    fun j k => (h (.impulse j) k).differentiable le_rfl z,
    fun k => (h .caloric k).differentiable le_rfl z,
    fun k => (h .energy k).differentiable le_rfl z⟩
  intro j l
  simp only [wet]
  fun_prop

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.baseTemp_pos
#print axioms Kasumi.Impact.Film.y_smooth
#print axioms Kasumi.Impact.Film.drift_smooth
#print axioms Kasumi.Impact.Film.lateral_smooth
#print axioms Kasumi.Impact.Film.film_coord
#print axioms Kasumi.Impact.Film.lateral_dx
#print axioms Kasumi.Impact.Film.wet_grad
#print axioms Kasumi.Impact.Film.wet_volume
#print axioms Kasumi.Impact.Film.wet_stress
#print axioms Kasumi.Impact.Film.wet_profile
#print axioms Kasumi.Impact.Film.wet_loss
#print axioms Kasumi.Impact.Film.wet_work
#print axioms Kasumi.Impact.Film.wet_vel
#print axioms Kasumi.Impact.Film.flux_smooth
#print axioms Kasumi.Impact.Film.wet_smooth
#print axioms Kasumi.Impact.Film.wet_regular
