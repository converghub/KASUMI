import ImpactInterfaceCore
import ImpactPiolaJump

/-! The material front is equivalent to conservation of the Eulerian
currents together with the entropy inequality, for compatible adiabatic
states with nonzero mass crossing. Conservation of reference density
follows from the rank-one jump and is not needed as extra data. -/
noncomputable section
namespace Kasumi.Impact.Interface
open Coupled Finset PhaseAffine

def update (w ν : Vec) : Mat := fun i j => eye i j + w i * ν j

theorem update_det (w ν : Vec) : jac (update w ν) = 1 + dot ν w := by
  simp +decide [update,eye,jac,Matrix.det_fin_three,dot,Fin.sum_univ_three]
  ring

theorem column_reference (B : Body) (x : X) (ν : Vec) (D : ℝ) (k : Axis) :
    Piola.normalFlux (Piola.column B k) ν D x = reference B x ν k := by
  rw [Piola.column_normal]
  simp only [reference,dot,mul_sum,mul_assoc,mul_comm (B.F x _ k)]

variable {l r : Body} {x : X} {ν : Vec} {D a b : ℝ} {u : Caloric}

theorem solid_piola (h : SolidFront l r x ν D u a b) (k : Axis) : Piola.Jump l r ν D x k := by
  have hm : Piola.normalFlux (mass l) ν D x = Piola.normalFlux (mass r) ν D x :=
    (normal_mass l x ν D).trans (h.mass.symm.trans (normal_mass r x ν D).symm)
  have hp : Piola.normalFlux (mass l) ν D x ≠ 0 := (normal_mass l x ν D).trans_ne h.crossing
  apply (Piola.crossing_iff hm hp).mpr
  intro i
  rw [column_reference,mul_comm (reference _ _ _ _)]
  change normal (mass l) x ν D * increment l r x i k = _
  rw [normal_mass,h.hadamard]

theorem deformation_update (hc : rate l x ν D ≠ 0)
    (hk : ∀ i k, rate l x ν D * increment l r x i k =
      (r.v x i - l.v x i) * reference l x ν k) :
    r.F x = stretch (update ((l.ρ x / rate l x ν D) • (r.v x - l.v x)) ν) (l.F x) := by
  funext i k
  have h : stretch (update ((l.ρ x / rate l x ν D) • (r.v x - l.v x)) ν) (l.F x) i k =
      l.F x i k + (r.v x i - l.v x i) * reference l x ν k / rate l x ν D := by
    simp only [stretch,update,add_mul,sum_add_distrib,eye,ite_mul,one_mul,zero_mul,
      sum_ite_eq,mem_univ,if_true,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,reference,mul_sum,sum_div]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [h,←hk, mul_div_cancel_left₀ _ hc]
  simp [increment]

theorem reference_density (hl : 0 < l.ρ x) (hr : 0 < r.ρ x)
    (hm : rate r x ν D = rate l x ν D) (hc : rate l x ν D ≠ 0)
    (hk : ∀ i k, rate l x ν D * increment l r x i k =
      (r.v x i - l.v x i) * reference l x ν k) :
    r.ρ x * jac (r.F x) = l.ρ x * jac (l.F x) := by
  let w := (l.ρ x / rate l x ν D) • (r.v x - l.v x)
  have hw : dot ν w = (l.ρ x / rate l x ν D) * dot ν (r.v x - l.v x) := by
    simp only [dot,w,Pi.smul_apply,smul_eq_mul,mul_left_comm (ν _) (l.ρ x / rate l x ν D),
      mul_sum]
  have h : r.ρ x * jac (update w ν) = l.ρ x := by
    rw [update_det,hw,volume_speed hl hr hm,volume,volume]
    field_simp
    ring
  have hmul (F G : Mat) : jac (stretch F G) = jac F * jac G :=
    Matrix.det_mul (Matrix.of F) (Matrix.of G)
  rw [deformation_update hc hk,hmul,←mul_assoc,h]

def conservative (l r : Body) (x : X) (ν : Vec) (D : ℝ) :=
  normal (mass r) x ν D = normal (mass l) x ν D ∧
  (∀ i, normal (momentum r i) x ν D = normal (momentum l i) x ν D) ∧
  normal (total r) x ν D = normal (total l) x ν D ∧
  ∀ k, Piola.Jump l r ν D x k

theorem solid_characterization (hn : dot ν ν = 1)
    (hl : SolidState l x ν u a) (hr : SolidState r x ν u b)
    (hW : Potential l.W l.P) (hw : r.W = l.W) (hp : r.P = l.P)
    (hc : rate l x ν D ≠ 0) :
    SolidFront l r x ν D u a b ↔
      conservative l r x ν D ∧ 0 ≤ rate l x ν D * (b-a) := by
  constructor
  · intro h
    obtain ⟨m,p,e,_⟩ := load_free hn (.solid h)
    exact ⟨⟨m,p,e,solid_piola h⟩,h.entropy⟩
  rintro ⟨⟨m,p,e,t⟩,hs⟩
  have hm : rate r x ν D = rate l x ν D := by simpa only [normal_mass] using m
  have ht : reference r x ν = reference l x ν := by
    funext k
    simpa only [column_reference] using (t k).1.symm
  have hk (i k : Axis) : rate l x ν D * increment l r x i k =
      (r.v x i - l.v x i) * reference l x ν k := by
    have h := ((Piola.jump_iff (L:=l) (R:=r) (n:=ν) (D:=D) (z:=x) m.symm).mp (t k)).2 i
    rw [column_reference,mul_comm (reference _ _ _ _)] at h
    change normal (mass l) x ν D * increment l r x i k = _ at h
    rwa [normal_mass] at h
  have hi (i : Axis) : force r x ν i - force l x ν i = rate l x ν D * (r.v x i - l.v x i) := by
    have h := p i
    rw [normal_momentum,normal_momentum,hm] at h
    linarith only [h]
  refine ⟨hl,hr,hW,hw,hp,reference_density hl.density hr.density hm hc hk,
    ht,hc,hm,hk,fun i => ?_,?_,hs⟩
  · rw [←hi,solid_force hr,solid_force hl,ht]
    simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]
    ring
  rw [normal_total,normal_total,hl.adiabatic,hr.adiabatic,hm] at e
  apply mul_left_cancel₀ hc
  linear_combination e + power_identity hl hr hm ht hk hi

end Kasumi.Impact.Interface
#print axioms Kasumi.Impact.Interface.update_det
#print axioms Kasumi.Impact.Interface.column_reference
#print axioms Kasumi.Impact.Interface.solid_piola
#print axioms Kasumi.Impact.Interface.deformation_update
#print axioms Kasumi.Impact.Interface.reference_density
#print axioms Kasumi.Impact.Interface.solid_characterization
