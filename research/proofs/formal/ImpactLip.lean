import ImpactRibbon

/-! The same oriented normal is used on both strip traces. The contact
law gives zero jumps in the mass, momentum and total energy fluxes. The
jump in the thermal current integrates to the work of interfacial slip. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge MeasureTheory PhaseAffine

theorem transverse_contact (B : Body) (z : X) (hv : B.v z 1 = 0) :
    mass B 2 z = 0 ∧
    (∀ r, momentum B r 2 z = Contact.momentum jointNormal 0 (Seam.state B z) r) ∧
    total B 2 z = Contact.energy jointNormal 0 (Seam.state B z) ∧
    thermal B 2 z = dot jointNormal (Seam.state B z).q := by
  have hm : mass B 2 z = 0 := by
    change B.ρ z * B.v z 1 = 0
    rw [hv,mul_zero]
  have ha : Contact.mass jointNormal 0 (Seam.state B z) = 0 := by
    simp [Contact.mass,Seam.state,jointNormal,dot,Fin.sum_univ_three,hv]
  have ht (r : Axis) : traction B r 2 z = Contact.traction jointNormal (Seam.state B z) r := by
    change stress B z r 1 = _
    simp [Contact.traction,Seam.state,jointNormal,dot,Fin.sum_univ_three]
  have hq : thermal B 2 z = dot jointNormal (Seam.state B z).q := by
    change mass B 2 z * B.e z + B.q z 1 = _
    simp [hm,Seam.state,jointNormal,dot,Fin.sum_univ_three]
  refine ⟨hm,fun r => ?_,?_,hq⟩
  · rw [momentum,Contact.momentum,hm,ha,ht,zero_mul,zero_mul]
  rw [total_formula,Contact.energy,hm,ha,hq,zero_mul,zero_mul,add_zero,zero_add]
  simp only [ht,dot,Seam.state]

theorem wet_lip_jump (d : Setup) (a : Fluid) (u : ℝ) (i : Bool) (j : Channel) (z : X) :
    j.flow (wet d a u true i) 2 (lip true z) -
      j.flow (wet d a u false i) 2 (lip false z) = j.weight * (2 * a.ρ * jointRate d) := by
  have hl := transverse_contact (wet d a u false i) (lip false z) rfl
  have hr := transverse_contact (wet d a u true i) (lip true z) rfl
  have law := joint_law d a u i z
  cases j with
  | density => simp [Channel.flow,Channel.weight,hr.1,hl.1]
  | impulse r =>
    simp only [Channel.flow,hr.2.1,hl.2.1,Channel.weight,zero_mul]
    simpa only [joint,zero_mul,add_zero] using law.jump r
  | energy =>
    simp only [Channel.flow,hr.2.2.1,hl.2.2.1,Channel.weight,zero_mul]
    simpa only [joint,Contact.storage,Contact.rim,zero_mul,add_zero] using law.total
  | caloric =>
    simp only [Channel.flow,hr.2.2.2,hl.2.2.2,Channel.weight,one_mul]
    exact (Contact.balance law).1.trans (joint_heat d a u i z)

/-- Only the pressure contributes to the transverse gas flux. The
tangential velocity can vary between the two traces. -/
theorem uniform_gas (B : Body) (l r : Line)
    (hv : ∀ z, B.v z 1 = 0) (hq : ∀ z, B.q z 1 = 0)
    (hs : ∀ z k, stress B z k 1 = if k = 1 then -B.p z else 0)
    (hp : ∀ z, B.p (lip false z) = B.p (lip true z)) :
    UniformY (.cell l r B) := by
  have hm (z : X) : mass B 2 z = 0 := by
    change B.ρ z * B.v z 1 = 0
    rw [hv,mul_zero]
  have ht (z : X) : thermal B 2 z = 0 := by
    change mass B 2 z * B.e z + B.q z 1 = 0
    rw [hm,hq,zero_mul,zero_add]
  have hn (k : Axis) (z : X) : traction B k 2 z = if k = 1 then -B.p z else 0 := hs z k
  have he (z : X) : total B 2 z = 0 := by
    rw [total_formula]
    simp [hm,ht,hn,ite_mul,hv]
  rw [UniformY]
  intro j z
  cases j <;> simp only [Channel.flow,hm,he,ht,momentum,hn,zero_mul,hp]

theorem uniform_branch (a : Fluid) (u : ℝ) (w : Scalar) (l r : Line) :
    UniformY (.cell l r (Pulse.branch a u w)) :=
  uniform_gas _ l r (fun _ => rfl) (fun _ => rfl)
    (fun z k => Pulse.stress_eq a.g a.ρ a.P u w z k 1) (fun _ => rfl)

theorem uniform_track (i : Incident) (p : Load) (f : ℝ → ℝ) (x t : ℝ) (l r : Line) :
    UniformY (i.track p f x t l r) := by
  unfold Incident.track
  split
  · exact uniform_branch _ _ _ _ _
  rw [Incident.packet]
  refine ⟨⟨uniform_branch _ _ _ _ _,?_⟩,uniform_branch _ _ _ _ _⟩
  unfold Incident.middle
  split
  · refine uniform_gas _ _ _ (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl)
    intro z k
    rw [Fan.Shear.stress_eq,Fan.stress_eq]
    rfl
  exact uniform_branch _ _ _ _ _

variable {a e : ℝ} {φ : Bool → Scalar}

/-- Equality before integration also applies to a fan with an apex on
the initial time slice. It needs no smooth extension across that apex. -/
theorem lip_side_eq (l r : Line) {C D : Current} (hc : Joined φ)
    (h : ∀ z, C 2 (lip false z) = D 2 (lip true z)) :
    side a e l r (test (φ false) C) 2 1 = side a e l r (test (φ true) D) 2 0 := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  let z : X := chart l r ((2 : Slot).insertNth 1 y)
  change width l r (y 0) * (φ false (lip false z) * C 2 (lip false z)) =
    width l r (y 0) * (φ true (lip true z) * D 2 (lip true z))
  rw [hc z,h z]

theorem uniform_inner {R : Row} (h : UniformY R) (j : Channel) (hc : Joined φ) :
    inner a e j (φ false) false R = inner a e j (φ true) true R := by
  induction R with
  | cell l r B =>
    rw [UniformY] at h
    exact lip_side_eq l r hc (h j)
  | join L R c q hL hR =>
    rw [UniformY] at h
    exact congrArg₂ (· + ·) (hL h.1) (hR h.2)

theorem lip_integrable (a e : ℝ) (l r : Line) {C : Current} (v : ℝ)
    (h : Continuous (C 2)) :
    IntegrableOn (fun y => width l r (y 0) * C 2 (chart l r ((2 : Slot).insertNth v y)))
      (footprint a e) volume := by
  have hw : Continuous (fun y : Vec => width l r (y 0)) := by
    unfold width pos
    fun_prop
  have hi : Continuous (fun y : Vec => (2 : Slot).insertNth (α := fun _ => ℝ) v y) := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_const
    · exact continuous_apply 2
  exact (hw.mul (h.comp ((chart_cont l r).comp hi))).integrableOn_Icc

theorem lip_side_jump (a e : ℝ) (l r : Line) {C D : Current} {Q : ℝ}
    (hl : Continuous (C 2)) (hr : Continuous (D 2))
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ)
    (h : ∀ z, D 2 (lip true z) - C 2 (lip false z) = Q) :
    side a e l r (test (φ true) D) 2 0 - side a e l r (test (φ false) C) 2 1 =
      Q * seamArea a e φ l r := by
  have it (b : Bool) (v : ℝ) {E : Current} (he : Continuous (E 2)) :=
    lip_integrable a e l r (C := test (φ b) E) v ((hp b).continuous.mul he)
  unfold side seamArea
  rw [←integral_sub (it true 0 hr) (it false 1 hl),←integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  let z : X := chart l r ((2 : Slot).insertNth 1 y)
  change width l r (y 0) * (φ true (lip true z) * D 2 (lip true z)) -
    width l r (y 0) * (φ false (lip false z) * C 2 (lip false z)) =
    Q * (width l r (y 0) * φ false (lip false z))
  rw [hc z,←mul_sub,←mul_sub,h z,mul_comm Q,mul_assoc]

theorem inner_jump {d : Setup} {a e : ℝ} {T : Ribbon} (h : Valid d a e T)
    (i : Bool) (j : Channel) {φ : Bool → Scalar}
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ) :
    inner a e j (φ true) true (sheet d true i T) -
      inner a e j (φ false) false (sheet d false i T) =
      j.weight * (2 * jointRate d * water (seamArea a e φ) T) := by
  induction T with
  | gas R =>
    rw [Valid] at h
    rw [sheet,sheet,uniform_inner h.2.1 j hc,sub_self,water,mul_zero,mul_zero]
  | liquid l r A u =>
    have jump := lip_side_jump a e l r
      (wet_smooth d A u false i j 2).continuous (wet_smooth d A u true i j 2).continuous
      hp hc (wet_lip_jump d A u i j)
    simp only [sheet,water,inner,Row.volume,Bool.false_eq_true,if_false,if_true]
    rw [jump]
    ring
  | solid l r A v =>
    simp only [sheet,water,inner,Row.volume,Bool.false_eq_true,if_false,if_true]
    rw [lip_side_eq l r hc (plate_lip d A v j),sub_self,mul_zero,mul_zero]
  | join L R c q hL hR =>
    rw [Valid] at h
    specialize hL h.1
    specialize hR h.2.1
    simp only [sheet,water,inner,Row.volume] at hL hR ⊢
    linear_combination hL + hR

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.transverse_contact
#print axioms Kasumi.Impact.Film.wet_lip_jump
#print axioms Kasumi.Impact.Film.uniform_gas
#print axioms Kasumi.Impact.Film.uniform_branch
#print axioms Kasumi.Impact.Film.uniform_track
#print axioms Kasumi.Impact.Film.lip_side_eq
#print axioms Kasumi.Impact.Film.uniform_inner
#print axioms Kasumi.Impact.Film.lip_integrable
#print axioms Kasumi.Impact.Film.lip_side_jump
#print axioms Kasumi.Impact.Film.inner_jump
