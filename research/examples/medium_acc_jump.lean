import medium_acc_state
import medium_acc_jump_scale

/-! Instantaneous traces on x = a t². Both fluid velocities and the
front speed vary in laboratory time, while the incident normal Mach
number is prescribed. The transverse velocity may be arbitrary. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven
open Reaction Material
open NormalTrace (j u localState)

def preShock (M a t Y : ℝ) := gasState t 1 (M+2*a) 1 Y

def postShock (M a t Y : ℝ) := gasState t (ratio M) (slip M+2*a) (tailK M) Y

structure Jump (M a t Y : ℝ) : Prop where
  admissible : FrontHeat.Admissible pistonGas normal (2*a*t)
    (preShock M a t Y) (postShock M a t Y)
  massFlux : j normal (2*a*t) (preShock M a t Y) = t^3*M
  machSq : StiffPhase.mn2 pistonGas (localState normal (preShock M a t Y)) (2*a*t) = M^2
  pressure : FrontHeat.p pistonGas (postShock M a t Y) -
    FrontHeat.p pistonGas (preShock M a t Y) = t^4*push (incident M)
  rev : FrontHeat.rev pistonGas normal (2*a*t) (preShock M a t Y) (postShock M a t Y) =
    t^5*Sweep.reversible (incident M)
  shock : FrontHeat.shock pistonGas normal (2*a*t) (preShock M a t Y) (postShock M a t Y) =
    t^5*Reaction.heat (incident M)
  shock_pos : 0 < FrontHeat.shock pistonGas normal (2*a*t) (preShock M a t Y) (postShock M a t Y)
  entropy_pos : 0 < FrontHeat.entropyFlux pistonGas normal (2*a*t) (postShock M a t Y) -
    FrontHeat.entropyFlux pistonGas normal (2*a*t) (preShock M a t Y)

variable {M t : ℝ} (hM : 1 < M) (ht : 0 < t) (a Y : ℝ)

theorem front_dilations :
    preShock M a t Y = dilate ht (upstream (M+2*a) (Y/t) 0) ∧
    postShock M a t Y = dilate ht (downstream (M+2*a) (Y/t) 0 (incident M) (prescribed hM).1.le) := by
  obtain ⟨hr,hm,_⟩ := prescribed hM
  have hR := one_pos.trans (ratio_gt hM)
  have h₀ := one_pos.trans hM
  have hu : M+2*a-incident M = slip M+2*a := by
    unfold incident slip ratio
    field_simp
    ring
  have hp : tailP M = 1/2+push (incident M) := by
    rw [push,max_eq_left hr.le,hm]
    unfold tailP incident
    field_simp
    ring
  have hv (U : ℝ) : ![t*U,Y,0] = fun i => t*(![U,Y/t,0] : Fin 3 → ℝ) i := by
    funext i
    fin_cases i
    · rfl
    · exact (mul_div_cancel₀ Y ht.ne').symm
    · exact (mul_zero _).symm
  unfold preShock postShock gasState
  rw [dif_pos ⟨ht,one_pos,one_pos⟩,dif_pos ⟨ht,hR,tailK_pos hM⟩]
  simp only [dilate,upstream,downstream,NormalTrace.State.mk.injEq,hu,hm,hv]
  refine ⟨⟨trivial,by ring,trivial⟩,rfl,?_,trivial⟩
  rw [tailK,hp]
  field_simp

include hM ht in
theorem jump : Jump M a t Y := by
  obtain ⟨hr,hm,_⟩ := prescribed hM
  obtain ⟨ha,hv,hs,hq,he⟩ := Sweep.compression_traces (M+2*a) (Y/t) 0 hr
  obtain ⟨hL,hR⟩ := front_dilations hM ht a Y
  have hd : M+2*a-mach (incident M) = 2*a := by rw [hm]; ring
  have hp := pressure_jump (M+2*a) (Y/t) 0 hr.le
  have hj := inlet_flux (M+2*a) (Y/t) 0 (incident M)
  rw [hd] at ha hv hs he hj
  rw [hm] at hj
  constructor <;> rw [hL]
  · rw [hR]
    exact dilate_face ht _ _ _ _ ha
  · rw [dilate_mass,hj]
  · rw [StiffPhase.mn2,StiffPhase.sound2,StiffPhase.effective]
    simp only [localState,dilate_speed,inlet_speed]
    simp only [dilate,upstream,pistonGas]
    field_simp
    ring
  · rw [hR]
    conv_rhs => rw [← hp]
    simp only [FrontHeat.p,pistonGas,dilate,sub_zero]
    ring
  · rw [hR,dilate_rev,hv]
  · rw [hR,dilate_shock _ _ _ _ _ ha,hs]
  · rw [hR,dilate_shock _ _ _ _ _ ha,hs]
    exact mul_pos (pow_pos ht _) hq
  · rw [hR]
    simp only [FrontHeat.entropyFlux,dilate_mass,dilate_entropy]
    rw [mul_assoc (t^3),mul_assoc (t^3),← mul_sub]
    exact mul_pos (pow_pos ht _) he

/-- With an existing compressive trace the entire moving RH locus at
the same speed consists of that trace and the incident state. This
claim concerns one face, without a similarity assumption on the
competing trace, and holds in any finite dimension. -/
theorem trace_dichotomy {A : Type*} [Fintype A] {g : StiffPhase.EOS} {n : A → ℝ}
    {D : ℝ} {L R X : NormalTrace.State A}
    (h : FrontHeat.Admissible g n D L R) (hp : L.p < R.p)
    (hx : FrontHeat.RH g n D L X) : X = L ∨ X = R := by
  have hs := Physics.strength g.exponent
    (NormalTrace.reduce n h.2.1 (FrontHeat.equivalent.mp h.1) hp).2 hp
  have hj : j n D L ≠ 0 :=
    (Hugoniot.derive g.exponent
      (NormalTrace.reduce n h.2.1 (FrontHeat.equivalent.mp h.1) hp).2 hp).1
  have eq {Y : NormalTrace.State A} (hy : FrontHeat.RH g n D L Y)
      (he : X.p = Y.p) : X = Y := by
    have hv : X.v = Y.v := by
      funext i
      have hm := (hx.momentum i).symm.trans (hy.momentum i)
      unfold FrontHeat.p at hm
      rw [← hx.mass,← hy.mass,he] at hm
      exact mul_left_cancel₀ hj (add_right_cancel hm)
    have hu : u n X = u n Y := by rw [u,u,hv]
    have hm := hx.mass.symm.trans hy.mass
    have hn : u n X - D ≠ 0 := right_ne_zero_of_mul (hx.mass.symm.trans_ne hj)
    rw [j,j,← hu] at hm
    have hr := mul_right_cancel₀ hn hm
    cases X
    cases Y
    simp only [NormalTrace.State.mk.injEq]
    exact ⟨hr,he,hv⟩
  rcases lt_trichotomy L.p X.p with h₁|h₁|h₁
  · have ht := Physics.strength g.exponent
      (NormalTrace.reduce n h.2.1 (FrontHeat.equivalent.mp hx) h₁).2 h₁
    have he : X.p / L.p = R.p / L.p := ht.2.2.1.symm.trans hs.2.2.1
    exact .inr (eq h.1 ((div_left_inj' L.pressure.ne').mp he))
  · exact .inl (eq ⟨rfl,fun _ => rfl,rfl⟩ h₁.symm)
  have hy : FrontHeat.RH g n D X L :=
    ⟨hx.mass.symm,fun i => (hx.momentum i).symm,hx.energyFlux.symm⟩
  have ht := Physics.strength g.exponent
    (NormalTrace.reduce n h.2.1 (FrontHeat.equivalent.mp hy) h₁).2 h₁
  exact (not_lt.mpr hs.1.le ht.2.1).elim

include hM ht in
theorem trace_iff (X : Wave.Gas) :
    FrontHeat.RH pistonGas normal (2*a*t) (preShock M a t Y) X ↔
      X = preShock M a t Y ∨ X = postShock M a t Y := by
  have h := jump hM ht a Y
  constructor
  · exact trace_dichotomy h.admissible ((FrontHeat.strict_iff h.admissible).1.mp h.shock_pos)
  rintro (rfl|rfl)
  · exact ⟨rfl,fun _ => rfl,rfl⟩
  exact h.admissible.1

end Kasumi.FreeBoundary.Medium.Driven
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.front_dilations
#print axioms Kasumi.FreeBoundary.Medium.Driven.jump
#print axioms Kasumi.FreeBoundary.Medium.Driven.trace_dichotomy
#print axioms Kasumi.FreeBoundary.Medium.Driven.trace_iff
