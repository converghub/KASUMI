import ImpactSolidModes

/-! Converse for a right-moving elastic front. At a single point, prescribe
uniaxial deformation and the constitutive law, but leave all velocity
components, the thermal energy and the propagation speed to the jump laws. -/
noncomputable section
namespace Kasumi.Impact.Solid
open Coupled Finset

structure LocalLaw (a : Material) (b : Body) (z : X) : Prop where
  pressure : b.p z = a.p
  insulated : b.q z 0 = 0
  inviscid : b.μ z = 0
  bulk : b.ζ z = 0
  stored : b.W (b.F z) = energy a (b.F z)
  derivative : b.P (b.F z) = gradient a (b.F z)

structure AxialTrace (a : Material) (b : Body) (z : X) (J : ℝ) : Prop extends LocalLaw a b z where
  oriented : 0 < J
  mass_ref : b.ρ z * J = a.ρ
  shape : b.F z = uniaxial J

theorem axial_trace (a : Material) {v : ℝ} (hv : v < a.c) (z : X) :
    AxialTrace a (body a v) z (stretchRatio a v) :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,ratio_pos a hv,div_mul_cancel₀ _ (ratio_pos a hv).ne',rfl⟩

theorem rest_trace (a : Material) (z : X) : AxialTrace a (body a 0) z 1 := by
  simpa only [stretchRatio,zero_div,sub_zero] using axial_trace a a.speed z

theorem through_mass (b : Body) (s : ℝ) (z : X) :
    through (mass b) s z = b.ρ z * (b.v z 0 - s) := by
  change b.ρ z * b.v z 0 - s * (b.ρ z * 1) = _
  ring

theorem through_momentum (b : Body) (s : ℝ) (z : X) (i : Axis) :
    through (momentum b i) s z = through (mass b) s z * b.v z i - stress b z i 0 := by
  change mass b 1 z * b.v z i - stress b z i 0 - s * (mass b 0 z * b.v z i - 0) =
    (mass b 1 z - s * mass b 0 z) * b.v z i - _
  ring

theorem through_total (b : Body) (s : ℝ) (z : X) (hq : b.q z 0 = 0) :
    through (total b) s z = through (mass b) s z * (b.e z + b.W (b.F z) - kinetic b z) +
      ∑ i, through (momentum b i) s z * b.v z i := by
  have ht : thermal b 1 z = mass b 1 z * b.e z := by
    change mass b 1 z * b.e z + b.q z 0 = _
    rw [hq,add_zero]
  have h₀ : thermal b 0 z = mass b 0 z * b.e z := add_zero _
  simp only [through,total,ht,h₀,Fin.sum_univ_three]
  ring

variable {a : Material} {b : Body} {z : X} {J s : ℝ}

theorem axial_of_planar (l : LocalLaw a b z) (hj : 0 < jac (b.F z))
    (hm : b.ρ z * jac (b.F z) = a.ρ) (hF : ∀ i j, j ≠ 0 → b.F z i j = eye i j)
    (ht : ∀ i, i ≠ 0 → stress b z i 0 = 0) : AxialTrace a b z (jac (b.F z)) := by
  refine ⟨l,hj,hm,(longitudinal_iff a hj hF).mp ?_⟩
  intro i hi
  have h := ht i hi
  rw [stress,l.inviscid,l.bulk,l.derivative,if_neg hi] at h
  simp only [mul_zero,zero_mul,add_zero,zero_add] at h
  have hr := pos_of_mul_pos_left (hm.symm ▸ a.density : 0 < b.ρ z * jac (b.F z)) hj.le
  exact (mul_eq_zero.mp h).resolve_left hr.ne'

theorem trace_stress (h : AxialTrace a b z J) (i : Axis) :
    stress b z i 0 = (-a.p + a.ρ * a.c^2 * (J-1)) * axis i := by
  rw [stress,h.inviscid,h.bulk,h.pressure,h.derivative,h.shape,uniaxial_stress]
  have he : eye i 0 = axis i := by fin_cases i <;> simp +decide [eye,axis]
  have hp : (if i = 0 then -a.p else 0) = -a.p * eye i 0 := by simp [eye,mul_ite]
  simp only [zero_mul,mul_zero,add_zero,hp,he]
  linear_combination a.c^2 * (J-1) * axis i * h.mass_ref

theorem rest_mass (a : Material) (s : ℝ) (z : X) :
    through (mass (body a 0)) s z = -s * a.ρ := by
  simp [through_mass,body,axial,stretchRatio,mul_comm]

theorem rest_momentum (a : Material) (s : ℝ) (z : X) (i : Axis) :
    through (momentum (body a 0) i) s z = a.p * axis i := by
  rw [through_momentum,trace_stress (rest_trace a z)]
  have hv : (body a 0).v z i = 0 := by fin_cases i <;> simp [body,axial]
  rw [hv]
  ring

theorem rest_total (a : Material) (s : ℝ) (z : X) :
    through (total (body a 0)) s z = -s * a.ρ * a.e := by
  rw [through_total _ _ _ (rest_trace a z).insulated,rest_mass,equipartition]
  simp [Fin.sum_univ_three,body,axial,stretchRatio,caloric]

theorem front_velocity (h : AxialTrace a b z J) (m : JumpAt b (body a 0) s z) :
    b.v z 0 = s * (1-J) := by
  have hm := m.mass_eq
  rw [through_mass,rest_mass] at hm
  have hr := pos_of_mul_pos_left (h.mass_ref.symm ▸ a.density : 0 < b.ρ z * J) h.oriented.le
  apply mul_left_cancel₀ hr.ne'
  linear_combination hm + s * h.mass_ref

theorem front_impulse (h : AxialTrace a b z J) (m : JumpAt b (body a 0) s z) (i : Axis) :
    s * b.v z i = a.c^2 * (1-J) * axis i := by
  have hp := m.momentum_eq i
  rw [through_momentum,m.mass_eq,rest_mass,trace_stress h,rest_momentum] at hp
  apply mul_left_cancel₀ a.density.ne'
  linear_combination -hp

theorem front_axial (h : AxialTrace a b z J) (hs : 0 < s) (m : JumpAt b (body a 0) s z) :
    b.v z = axial (b.v z 0) 0 := by
  funext i
  have hp := front_impulse h m i
  apply mul_left_cancel₀ hs.ne'
  fin_cases i <;> simp [axis,axial] at hp ⊢ <;> exact hp

theorem speed_selection (h : AxialTrace a b z J) (hs : 0 < s) (m : JumpAt b (body a 0) s z) :
    b.v z 0 = 0 ∨ s = a.c := by
  have hp := front_impulse h m 0
  rw [show axis 0 = 1 from rfl,mul_one,front_velocity h m,←mul_assoc,←sq] at hp
  rcases eq_or_ne (1-J) 0 with h₀ | h₁
  · left
    rw [front_velocity h m,h₀,mul_zero]
  · right
    exact (sq_eq_sq₀ hs.le a.speed.le).mp (mul_right_cancel₀ h₁ hp)

theorem shape_selection (h : AxialTrace a b z J) (hs : 0 < s) (m : JumpAt b (body a 0) s z) :
    J = stretchRatio a (b.v z 0) := by
  have hv := front_velocity h m
  unfold stretchRatio
  rcases speed_selection h hs m with hz | hc
  · rw [hz] at hv ⊢
    have he := (mul_eq_zero.mp hv.symm).resolve_left hs.ne'
    rw [zero_div]
    linarith
  · rw [hc] at hv
    rw [hv,mul_div_cancel_left₀ _ a.speed.ne']
    ring

theorem thermal_selection (h : AxialTrace a b z J) (hs : 0 < s) (m : JumpAt b (body a 0) s z) :
    b.e z = caloric a J := by
  have hw : b.W (b.F z) = kinetic b z := by
    rw [h.stored,h.shape,shape_selection h hs m]
    have e : energy a (uniaxial (stretchRatio a (b.v z 0))) = (b.v z 0)^2/2 := stored a _ z
    rw [e,kinetic,front_axial h hs m]
    simp [Fin.sum_univ_three,axial]
  have ht := m.total_eq
  rw [through_total _ _ _ h.insulated,m.mass_eq,rest_mass,hw,add_sub_cancel_right,rest_total] at ht
  have sum : (∑ i, through (momentum b i) s z * b.v z i) = a.p * b.v z 0 := by
    simp [m.momentum_eq,rest_momentum,Fin.sum_univ_three,axis]
  rw [sum,front_velocity h m] at ht
  apply mul_left_cancel₀ (mul_pos hs a.density).ne'
  rw [caloric,mul_add,mul_assoc s a.ρ (a.p * _ / _),mul_div_cancel₀ _ a.density.ne']
  linear_combination -ht

theorem trace_agreement (h : AxialTrace a b z J) {v : ℝ} (hv : b.v z = axial v 0)
    (hj : J = stretchRatio a v) (he : b.e z = caloric a J) (r : ℝ) :
    JumpAt b (body a v) r z := by
  have h' : AxialTrace a (body a v) z J := by
    have hr := hj ▸ h.oriented
    have hvc : v < a.c := (div_lt_one a.speed).mp (sub_pos.mp hr)
    rw [hj]
    exact axial_trace a hvc z
  have hd := mul_right_cancel₀ h.oriented.ne' (h.mass_ref.trans h'.mass_ref.symm)
  have hu : b.v z = (body a v).v z := hv
  have hm : through (mass b) r z = through (mass (body a v)) r z := by
    rw [through_mass,through_mass,hd,hu]
  have hp (i) : through (momentum b i) r z = through (momentum (body a v) i) r z := by
    rw [through_momentum,through_momentum,hm,hu,trace_stress h,trace_stress h']
  have hc : b.e z = (body a v).e z := by rw [he,hj]; rfl
  refine ⟨hm,hp,?_⟩
  rw [through_total _ _ _ h.insulated,through_total _ _ _ h'.insulated,hm,hc,h.stored,h'.stored,
    h.shape,h'.shape]
  simp only [kinetic,hp,hu]

/-- This selects all three velocity components, speed, stretch and thermal
energy from the three conservation laws. An unchanged state leaves the
front speed undetermined. -/
theorem classification (h : AxialTrace a b z J) (hs : 0 < s) :
    JumpAt b (body a 0) s z ↔
      b.v z = axial (b.v z 0) 0 ∧ J = stretchRatio a (b.v z 0) ∧
      b.e z = caloric a J ∧ (b.v z 0 = 0 ∨ s = a.c) := by
  constructor
  · intro m
    exact ⟨front_axial h hs m,shape_selection h hs m,thermal_selection h hs m,speed_selection h hs m⟩
  · rintro ⟨hv,hj,he,r⟩
    have q := trace_agreement h hv hj he s
    rcases r with hz | hc
    · rwa [hz] at q
    · subst s
      have hr := hj ▸ h.oriented
      have m := jump a ((div_lt_one a.speed).mp (sub_pos.mp hr)) z
      exact ⟨q.mass_eq.trans m.mass_eq,fun i => (q.momentum_eq i).trans (m.momentum_eq i),
        q.total_eq.trans m.total_eq⟩

/-- With the tangential columns preserved and no tangential load, the
longitudinal shape, impedance law and upper speed bound are consequences
of constitutive response, reference mass and conservation. -/
theorem planar_selection (l : LocalLaw a b z) (hj : 0 < jac (b.F z))
    (hm : b.ρ z * jac (b.F z) = a.ρ) (hF : ∀ i j, j ≠ 0 → b.F z i j = eye i j)
    (ht : ∀ i, i ≠ 0 → stress b z i 0 = 0) (hs : 0 < s) (m : JumpAt b (body a 0) s z) :
    let v := b.v z 0
    v < a.c ∧ b.v z = axial v 0 ∧ b.F z = uniaxial (stretchRatio a v) ∧
    b.e z = caloric a (stretchRatio a v) ∧ stress b z 0 0 = -(a.p + impedance a * v) ∧
    (v = 0 ∨ s = a.c) := by
  have h := axial_of_planar l hj hm hF ht
  obtain ⟨hv,hr,he,hc⟩ := (classification h hs).mp m
  have hp : 0 < stretchRatio a (b.v z 0) := hr ▸ hj
  refine ⟨(div_lt_one a.speed).mp (sub_pos.mp hp),hv,h.shape.trans (congrArg uniaxial hr),
    he.trans (congrArg (caloric a) hr),?_,hc⟩
  rw [trace_stress h,hr,show axis 0 = 1 from rfl]
  simp [stretchRatio,impedance]
  field_simp [a.speed.ne']
  ring

end Kasumi.Impact.Solid
#print axioms Kasumi.Impact.Solid.axial_trace
#print axioms Kasumi.Impact.Solid.rest_trace
#print axioms Kasumi.Impact.Solid.through_mass
#print axioms Kasumi.Impact.Solid.through_momentum
#print axioms Kasumi.Impact.Solid.through_total
#print axioms Kasumi.Impact.Solid.axial_of_planar
#print axioms Kasumi.Impact.Solid.trace_stress
#print axioms Kasumi.Impact.Solid.rest_mass
#print axioms Kasumi.Impact.Solid.rest_momentum
#print axioms Kasumi.Impact.Solid.rest_total
#print axioms Kasumi.Impact.Solid.front_velocity
#print axioms Kasumi.Impact.Solid.front_impulse
#print axioms Kasumi.Impact.Solid.front_axial
#print axioms Kasumi.Impact.Solid.speed_selection
#print axioms Kasumi.Impact.Solid.shape_selection
#print axioms Kasumi.Impact.Solid.thermal_selection
#print axioms Kasumi.Impact.Solid.trace_agreement
#print axioms Kasumi.Impact.Solid.classification
#print axioms Kasumi.Impact.Solid.planar_selection
