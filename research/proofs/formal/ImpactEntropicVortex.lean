import ImpactEntropicMach
import ImpactRealize

/-! The same shear realizes the same signed incoming vorticity on
both shocks. Laboratory Mach numbers scale inversely with each gas
sound speed. One may prescribe the laboratory Mach number on either
run, with a common absolute tolerance in the two upstream fields. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Coupled Echo

variable {o : Shot} {a b : Fluid} {S : Stack} {V t Ω ε δ : ℝ}

theorem profile_target (ha : Fits o a) (hs : S.gas = incident o a)
    (hv : 0 ≤ V) (hδ : 0 < δ) (he : δ ≤ ε*a.c)
    (hf : S.f = Pulse.profile (o.speed*t) V δ Ω) :
    target S (V/a.c) (normal o a) Ω ε t := by
  let f := Pulse.profile (o.speed*t) V δ Ω
  have h : ContDiff ℝ 2 f := Pulse.profile_smooth _ _ _ _
  obtain ⟨_,hr,hj⟩ := Pulse.transmission a o.rise f h 0
  have heq : V/a.c*a.c = V := div_mul_cancel₀ _ a.c_pos.ne'
  simp only [target,upstreamMach,signal_up,signal_down,hs,hf,incident]
  refine ⟨rfl,fun z => ?_,fun z hx => ?_,fun z hx ht => ?_⟩
  · apply Pulse.mach_bound a (div_nonneg hv a.c_pos.le)
    change |Pulse.pulse f 1 0 0 z - V/a.c*a.c| < ε*a.c
    rw [heq]
    exact (Pulse.profile_bound _ _ _ hδ _).trans_le he
  · exact (hj z (by rw [add_zero]; exact hx)).2.2.2.2
  change z 1 = a.s o.d*z 0 at hx
  have hw : 1*(z 1-0*z 0-0)+0 = o.speed*t := by
    rw [hx,ht,ha.s,zero_mul,sub_zero,sub_zero,one_mul,add_zero]
  have hu : Pulse.pulse f 1 0 0 z = V := by
    rw [Pulse.pulse,hw]
    exact Pulse.profile_value _ _ _ _
  have hΩ : Pulse.curl₂ (Pulse.branch a 0 (Pulse.pulse f 1 0 0)) z = Ω := by
    rw [Pulse.curl₂,Pulse.curl hr,Pulse.pulse_omega f h,hw,mul_one]
    exact (congrArg Neg.neg (Pulse.profile_rate _ _ _ hδ)).trans (neg_neg Ω)
  have hi := (hj z (by rw [add_zero]; exact hx)).2.2.2.2
  have hm : FrontHeat.mach a.g (a.state 0 (Pulse.pulse f 1 0 0 z)) = V/a.c := by
    rw [Pulse.incoming_mach,hu,abs_of_nonneg hv]
  have hΩ' := hi.trans (congrArg (a.r o.d * ·) hΩ)
  exact ⟨hm,hΩ,hΩ',fun hn => ((congrArg abs hΩ).trans_lt
    (Pulse.strict_gain a o.rise hn)).trans_eq (congrArg abs hΩ').symm⟩

theorem shared_vortex (ha : Fits o a) (hb : Fits o b) (hv : 0 ≤ V) (he : 0 < ε)
    (Ω t : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧
      (∀ S : Stack, S.gas = incident o a → S.f = f → target S (V/a.c) (normal o a) Ω ε t) ∧
      (∀ T : Stack, T.gas = incident o b → T.f = f → target T (V/b.c) (normal o b) Ω ε t) := by
  let δ := min (ε*a.c) (ε*b.c)
  have hδ : 0 < δ := lt_min (mul_pos he a.c_pos) (mul_pos he b.c_pos)
  exact ⟨Pulse.profile (o.speed*t) V δ Ω,Pulse.profile_smooth _ _ _ _,
    fun _ hs => profile_target ha hs hv hδ (min_le_left _ _),
    fun _ hs => profile_target hb hs hv hδ (min_le_right _ _)⟩

theorem sound_order (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ) : b.c < a.c := by
  have h := normal_strict ha hb hg
  have hp : 0 < o.speed := div_pos o.Z_pos o.density
  rw [normal,normal,ha.s,hb.s,div_lt_div_iff₀ a.c_pos b.c_pos] at h
  exact lt_of_mul_lt_mul_left h hp.le

theorem laboratory_mach (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    {M : ℝ} (hm : 0 ≤ M) (he : 0 < ε) (Ω t : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧
      (∀ S : Stack, S.gas = incident o a → S.f = f → target S M (normal o a) Ω ε t) ∧
      (∀ T : Stack, T.gas = incident o b → T.f = f →
        target T (M*a.c/b.c) (normal o b) Ω ε t) ∧
      (0 < M → M < M*a.c/b.c) := by
  obtain ⟨f,hf,hs,ht⟩ := shared_vortex ha hb (mul_nonneg hm a.c_pos.le) he Ω t
  rw [mul_div_cancel_right₀ _ a.c_pos.ne'] at hs
  exact ⟨f,hf,hs,ht,fun h => (lt_div_iff₀ b.c_pos).mpr
    (mul_lt_mul_of_pos_left (sound_order ha hb hg) h)⟩

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.profile_target
#print axioms Kasumi.Impact.Entropic.shared_vortex
#print axioms Kasumi.Impact.Entropic.sound_order
#print axioms Kasumi.Impact.Entropic.laboratory_mach
