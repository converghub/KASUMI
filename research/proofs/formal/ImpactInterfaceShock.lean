import ImpactInterfaceFlux

/-! A thermoelastic discontinuity. The volume is specific volume. The stored
energy may depend on the entire deformation. The thermal part uses specific
volume and entropy, with positive temperature and the pressure derivative at
both states. A material Hugoniot relation is imposed instead of prescribing
the Eulerian thermal or total flux jump. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled Finset PhaseAffine

def volume (b : Body) (x : X) := (b.ρ x)⁻¹
def reference (b : Body) (x : X) (ν : Vec) : Vec :=
  fun a => ∑ j, b.ρ x * b.F x j a * ν j
def viscousForce (b : Body) (x : X) (ν : Vec) : Vec := fun i =>
  ∑ j, ((if i = j then b.ζ x * trace (grad b x) else 0) +
    2 * b.μ x * sym (grad b x) i j) * ν j

theorem resolve_force (b : Body) (x : X) (ν : Vec) (i : Axis) :
    force b x ν i = dot (b.P (b.F x) i) (reference b x ν) - b.p x * ν i +
      viscousForce b x ν i := by
  have hp : dot (b.P (b.F x) i) (reference b x ν) =
      ∑ j, b.ρ x * elastic (b.P (b.F x)) (b.F x) i j * ν j := by
    simp only [dot,reference,elastic,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  rw [hp]
  simp only [force,dot,stress,viscousForce,add_mul,sum_add_distrib,ite_mul,zero_mul,
    sum_ite_eq,mem_univ,if_true]
  ring

structure Caloric where
  U : ℝ → ℝ → ℝ
  increases : ∀ τ, 0 < τ → StrictMono (U τ)

structure SolidState (b : Body) (x : X) (ν : Vec) (u : Caloric) (s : ℝ) : Prop where
  solid : b.solid = true
  density : 0 < b.ρ x
  orientation : 0 < jac (b.F x)
  temperature : 0 < b.θ x
  energy : b.e x = u.U (volume b x) s
  thermal : HasDerivAt (u.U (volume b x)) (b.θ x) s
  pressure : HasDerivAt (fun τ => u.U τ s) (-b.p x) (volume b x)
  adiabatic : dot ν (b.q x) = 0
  inviscid : viscousForce b x ν = 0

def increment (l r : Body) (x : X) := r.F x - l.F x
def work (l r b : Body) (x : X) :=
  contract (b.P (b.F x)) (increment l r x) - b.p x * (volume r x - volume l x)

structure SolidFront (l r : Body) (x : X) (ν : Vec) (D : ℝ) (u : Caloric)
    (a b : ℝ) : Prop where
  left : SolidState l x ν u a
  right : SolidState r x ν u b
  potential : Potential l.W l.P
  commonW : r.W = l.W
  commonP : r.P = l.P
  massReference : r.ρ x * jac (r.F x) = l.ρ x * jac (l.F x)
  direction : reference r x ν = reference l x ν
  crossing : rate l x ν D ≠ 0
  mass : rate r x ν D = rate l x ν D
  hadamard : ∀ i k, rate l x ν D * increment l r x i k =
    (r.v x i - l.v x i) * reference l x ν k
  impulse : ∀ i, dot (r.P (r.F x) i - l.P (l.F x) i) (reference l x ν) -
    (r.p x - l.p x) * ν i = rate l x ν D * (r.v x i - l.v x i)
  hugoniot : r.e x - l.e x + (r.W (r.F x) - l.W (l.F x)) =
    (work l r l x + work l r r x) / 2
  entropy : 0 ≤ rate l x ν D * (b-a)

/-- First change specific volume along the upstream isentrope. Then
change entropy at the downstream volume. The direction is phase specific. -/
def isentropic (l r : Body) (x : X) (ν : Vec) (D : ℝ) (u : Caloric) (a b : ℝ) :=
  let s := if 0 ≤ rate l x ν D then a else b
  rate l x ν D * (u.U (volume r x) s - u.U (volume l x) s)

def heating (l r : Body) (x : X) (ν : Vec) (D : ℝ) (u : Caloric) (a b : ℝ) :=
  let τ := if 0 ≤ rate l x ν D then volume r x else volume l x
  rate l x ν D * (u.U τ b - u.U τ a)

variable {l r : Body} {x : X} {ν : Vec} {D a b : ℝ} {u : Caloric}

theorem solid_force {B : Body} {s : ℝ} (h : SolidState B x ν u s) (i : Axis) :
    force B x ν i = dot (B.P (B.F x) i) (reference B x ν) - B.p x * ν i := by
  rw [resolve_force,h.inviscid,Pi.zero_apply,add_zero]

theorem impulse_jump (h : SolidFront l r x ν D u a b) (i : Axis) :
    force r x ν i - force l x ν i = rate l x ν D * (r.v x i - l.v x i) := by
  rw [solid_force h.right,solid_force h.left,h.direction,←h.impulse]
  simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]
  ring

theorem volume_speed (hl : 0 < l.ρ x) (hr : 0 < r.ρ x)
    (hm : rate r x ν D = rate l x ν D) :
    dot ν (r.v x - l.v x) = rate l x ν D * (volume r x - volume l x) := by
  have he (B : Body) (hB : 0 < B.ρ x) :
      rate B x ν D * volume B x = dot ν (B.v x) - D := by
    rw [rate,volume,mul_comm (B.ρ x),mul_assoc,mul_inv_cancel₀ hB.ne',mul_one]
  rw [mul_sub,he l hl,←hm,he r hr]
  simp only [dot,Pi.sub_apply,mul_sub,sum_sub_distrib]
  ring

theorem material_power (hl : 0 < l.ρ x) (hr : 0 < r.ρ x)
    (hm : rate r x ν D = rate l x ν D)
    (hk : ∀ i k, rate l x ν D * increment l r x i k =
      (r.v x i - l.v x i) * reference l x ν k) {B : Body} {s : ℝ}
    (hs : SolidState B x ν u s) (hν : reference B x ν = reference l x ν) :
    dot (force B x ν) (r.v x - l.v x) = rate l x ν D * work l r B x := by
  have hp : dot (force B x ν) (r.v x - l.v x) =
      (∑ i, dot (B.P (B.F x) i) (reference l x ν) * (r.v x i - l.v x i)) -
      B.p x * dot ν (r.v x - l.v x) := by
    simp only [dot,solid_force hs,hν,Pi.sub_apply,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]
  rw [hp,volume_speed hl hr hm,work,mul_sub _ (contract _ _),mul_left_comm (rate _ _ _ _) (B.p x)]
  congr 1
  simp only [dot,contract,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [mul_left_comm (rate _ _ _ _),hk]
  ring

/-- Power balance under momentum and deformation compatibility, without
using the first law. The only remaining scalar residual is Hugoniot's. -/
theorem power_identity (hl : SolidState l x ν u a) (hr : SolidState r x ν u b)
    (hm : rate r x ν D = rate l x ν D) (hν : reference r x ν = reference l x ν)
    (hk : ∀ i k, rate l x ν D * increment l r x i k =
      (r.v x i - l.v x i) * reference l x ν k)
    (hi : ∀ i, force r x ν i - force l x ν i = rate l x ν D * (r.v x i - l.v x i)) :
    dot (force r x ν) (r.v x) - dot (force l x ν) (l.v x) =
      rate l x ν D * ((work l r l x + work l r r x)/2 +
        (kinetic r x - kinetic l x)) := by
  rw [mul_add,←mul_div_assoc,mul_add,←material_power hl.density hr.density hm hk hl rfl,
    ←material_power hl.density hr.density hm hk hr hν]
  simp only [dot,kinetic,Pi.sub_apply,sum_div,←sum_sub_distrib,←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  linear_combination (r.v x i + l.v x i)/2 * hi i

theorem solid_work (h : SolidFront l r x ν D u a b) :
    dot (force r x ν) (r.v x) - dot (force l x ν) (l.v x) =
      rate l x ν D * (r.e x - l.e x + (r.W (r.F x) - l.W (l.F x)) +
        (kinetic r x - kinetic l x)) := by
  rw [h.hugoniot]
  exact power_identity h.left h.right h.mass h.direction h.hadamard (impulse_jump h)

theorem solid_total (h : SolidFront l r x ν D u a b) :
    normal (total r) x ν D - normal (total l) x ν D = 0 := by
  rw [normal_total,normal_total,h.left.adiabatic,h.right.adiabatic,h.mass]
  linear_combination -solid_work h

theorem solid_thermal (h : SolidFront l r x ν D u a b) :
    normal (thermal r) x ν D - normal (thermal l) x ν D =
      isentropic l r x ν D u a b + heating l r x ν D u a b := by
  rw [normal_thermal,normal_thermal,h.left.adiabatic,h.right.adiabatic,h.mass,h.left.energy,
    h.right.energy]
  unfold isentropic heating
  split <;> ring

theorem heating_sign (h : SolidFront l r x ν D u a b) :
    0 ≤ heating l r x ν D u a b ∧ (0 < heating l r x ν D u a b ↔ a ≠ b) := by
  have hp := h.entropy
  unfold heating
  rcases lt_or_gt_of_ne h.crossing with hn|hn
  · rw [if_neg (not_le.mpr hn)]
    have hb := sub_nonpos.mp (nonpos_of_mul_nonneg_right hp hn)
    have hm := u.increases _ (inv_pos.mpr h.left.density)
    refine ⟨mul_nonneg_of_nonpos_of_nonpos hn.le (sub_nonpos.mpr (hm.monotone hb)),?_⟩
    constructor
    · rintro _ rfl
      simp_all only [sub_self,mul_zero,lt_self_iff_false]
    · exact fun ne => mul_pos_of_neg_of_neg hn (sub_neg.mpr (hm (hb.lt_of_ne ne.symm)))
  rw [if_pos hn.le]
  have hb := sub_nonneg.mp (nonneg_of_mul_nonneg_right hp hn)
  have hm := u.increases _ (inv_pos.mpr h.right.density)
  refine ⟨mul_nonneg hn.le (sub_nonneg.mpr (hm.monotone hb)),?_⟩
  constructor
  · rintro _ rfl
    simp_all only [sub_self,mul_zero,lt_self_iff_false]
  exact fun ne => mul_pos hn (sub_pos.mpr (hm (hb.lt_of_ne ne)))

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.resolve_force
#print axioms Kasumi.Impact.Interface.solid_force
#print axioms Kasumi.Impact.Interface.impulse_jump
#print axioms Kasumi.Impact.Interface.volume_speed
#print axioms Kasumi.Impact.Interface.material_power
#print axioms Kasumi.Impact.Interface.power_identity
#print axioms Kasumi.Impact.Interface.solid_work
#print axioms Kasumi.Impact.Interface.solid_total
#print axioms Kasumi.Impact.Interface.solid_thermal
#print axioms Kasumi.Impact.Interface.heating_sign
