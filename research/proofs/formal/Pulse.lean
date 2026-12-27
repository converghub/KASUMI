import AmplifySlab

/-! A transported tangential wave on the pressure-dependent stationary
shear solution. A nonconstant translation changes both energy and momentum
flux derivatives. Its material derivative vanishes phase by phase. -/
noncomputable section
namespace Kasumi.Pulse
open Real Finset SlipShock SlipLink EulerRay
open Amplify (Side Z field planar)
open MovingPatch (Slots Patch Solves)
open PhaseDrag (Law)
open NormalTrace (State)
open StiffPhase (EOS)

def addWave (n : Axis A) (Q : State A) (r : Rates A) (d : ℝ) : Rates A :=
  ⟨r.dm,fun a => r.dp a + EulerRay.mass n Q * (![0,d] : A → ℝ) a,
   r.dE + EulerRay.mass n Q * Q.v 1 * d,fun a => r.dv a + (![0,d] : A → ℝ) a⟩

theorem boost_aux {g : EOS} {n : Axis A} (hn : n.ν 1 = 0)
    {q : ℝ → State A} {t d : ℝ} {r : Rates A} {f : ℝ → ℝ}
    (ha : Along g n q t r) (hf : HasDerivAt f d t) (hz : f t = 0) :
    Along g n (fun y => FrontHeat.boost ![0,f y] (q y)) t (addWave n (q t) r d) := by
  have hv (y : ℝ) : NormalTrace.u n.ν (FrontHeat.boost ![0,f y] (q y)) =
      NormalTrace.u n.ν (q y) := by
    simp [NormalTrace.u,FrontHeat.boost,Fin.sum_univ_two,hn]
  have hm (y : ℝ) : EulerRay.mass n (FrontHeat.boost ![0,f y] (q y)) = EulerRay.mass n (q y) := by
    unfold EulerRay.mass NormalTrace.j
    rw [hv]
    rfl
  have hp (y : ℝ) (a : A) : mom g n (FrontHeat.boost ![0,f y] (q y)) a =
      mom g n (q y) a + EulerRay.mass n (q y) * (![0,f y] : A → ℝ) a := by
    rw [mom,hm,mom]
    simp only [FrontHeat.boost,FrontHeat.p]
    ring
  have he (y : ℝ) : total g n (FrontHeat.boost ![0,f y] (q y)) =
      total g n (q y) + f y * mom g n (q y) 1 + EulerRay.mass n (q y) * (f y)^2/2 := by
    have h := FrontHeat.power_shift g n.ν ![0,f y] n.D (q y)
    simpa [FrontHeat.speed,Fin.sum_univ_two,hn,total,mom,EulerRay.mass] using h
  refine ⟨?_,fun a => ?_,?_,fun a => ?_⟩
  · simp_rw [hm]
    exact ha.mass_eq
  · simp_rw [hp]
    fin_cases a
    · simpa [addWave] using (ha.mom_eq 0)
    simpa [addWave,hz] using (ha.mom_eq 1).add (ha.mass_eq.mul hf)
  · simp_rw [he]
    have h := (ha.energy_eq.add (hf.mul (ha.mom_eq 1))).add
      ((ha.mass_eq.mul (hf.pow 2)).div_const 2)
    convert h using 1
    simp [addWave,hz,mom,hn]
    ring
  fin_cases a
  · simpa [addWave,FrontHeat.boost] using ha.vel_eq 0
  simpa [addWave,FrontHeat.boost] using (ha.vel_eq 1).add hf

theorem varying {g : EOS} {n : Axis A} (hn : n.ν 1 = 0)
    {Q : ℝ → ℝ → State A} {t d : ℝ} {r : Rates A} {f : ℝ → ℝ}
    (ha : Along g n (Q (f t)) t r) (hf : HasDerivAt f d t)
    (he : ∀ᶠ y in nhds t, Q (f y) y = FrontHeat.boost ![0,f y-f t] (Q (f t) y)) :
    Along g n (fun y => Q (f y) y) t (addWave n (Q (f t) t) r d) := by
  have u := boost_aux hn ha (hf.sub_const (f t)) (sub_self _)
  exact ⟨u.mass_eq.congr_of_eventuallyEq (he.mono fun _ h => congrArg (EulerRay.mass n) h),
    fun a => (u.mom_eq a).congr_of_eventuallyEq (he.mono fun _ h =>
      congrArg (fun x => mom g n x a) h),
    u.energy_eq.congr_of_eventuallyEq (he.mono fun _ h => congrArg (total g n) h),
    fun a => (u.vel_eq a).congr_of_eventuallyEq (he.mono fun _ h =>
      congrArg (fun x => x.v a) h)⟩

theorem shift {r z y : ℝ} (hr : r=1 ∨ r= -1) (ha : 0 < z-y) (hb : z-y < 1)
    (D f c : ℝ) (i : I) :
    q r D f z y i = FrontHeat.boost ![0,f-c] (q r D c z y i) := by
  have hv : velocity r D f (z-y) i = fun a =>
      velocity r D c (z-y) i a + (![0,f-c] : A → ℝ) a := by
    funext a
    fin_cases a <;> simp [velocity]
  simp [q,hr,ha,hb,FrontHeat.boost,hv]

def delayTerm (r z : ℝ) := (log (u r z) - log (1-r*z))/6
def delay (r z x : ℝ) := x/2 + (delayTerm r (Z r z x) - delayTerm r z)
def wave (r z : ℝ) (C : ℝ → ℝ) (t x : ℝ) := C (t-delay r z x)
def rate (r z : ℝ) (C : ℝ → ℝ) (t x : ℝ) := deriv C (t-delay r z x)

variable {r z x : ℝ} (hz : 0 < z) (hb : z < 1) (hs : Side r x)

theorem origin (r z : ℝ) : delay r z 0 = 0 := by simp [delay,Amplify.at_zero]

include hz hb hs
theorem dtau : HasDerivAt (delay r z) (1 / u r (Z r z x)) x := by
  obtain ⟨ha,hc⟩ := Amplify.bounds hz hb hs
  have hu := (u_range (Amplify.sign hs) ha hc).1.ne'
  have hp : 0 < 1-r*Z r z x := by
    rcases Amplify.sign hs with rfl|rfl <;> linarith only [ha,hc]
  have h := (AmplifySlab.dz hz hb hs).const_mul r
  have h₁ := (h.const_add 2).log hu
  have h₂ := ((hasDerivAt_const x (1:ℝ)).sub h).log hp.ne'
  convert ((hasDerivAt_id' x).div_const 2).add
    (((h₁.sub h₂).div_const 6).sub_const (delayTerm r z)) using 1
  unfold u at *
  field_simp
  unfold Amplify.speed
  ring

omit hz hb hs

variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (D : ℝ)
  {C : ℝ → ℝ} (hC : Differentiable ℝ C) (t : ℝ) {h : I → I → ℝ}

def pulse (r D z : ℝ) (C : ℝ → ℝ) (h : I → I → ℝ) : Patch I A Unit where
  q := fun t x => field r D (wave r z C t x) z x
  k := fun t x => Amplify.links (field r D (wave r z C t x) z x)
  h := fun _ _ => h
  r := fun t x j i =>
    let Q := field r D (wave r z C t x) z x i
    match j with
    | none => addWave (time A) Q Amplify.rest (rate r z C t x)
    | some none => addWave (n D) Q (Amplify.gradient r (wave r z C t x) z x (some none) i)
        (-rate r z C t x / u r (Z r z x))
    | some (some _) => Amplify.rest
  lateral := fun t x _ _ => field r D (wave r z C t x) z x

include hC in
theorem time_wave (r z x : ℝ) : HasDerivAt (fun s => wave r z C s x) (rate r z C t x) t := by
  simpa [wave,rate,Function.comp_def] using (hC _).hasDerivAt.comp t
    ((hasDerivAt_id' t).sub_const (delay r z x))

include hz hb hs
include hC in
theorem space_wave : HasDerivAt (wave r z C t) (-rate r z C t x / u r (Z r z x)) x := by
  convert (hC _).hasDerivAt.comp x ((hasDerivAt_const x t).sub (dtau hz hb hs)) using 1
  unfold rate
  ring

theorem cancel (c d : ℝ) (i : I) :
    EulerRay.mass (time A) (field r D c z x i) * d +
    EulerRay.mass (n D) (field r D c z x i) * (-d/u r (Z r z x)) = 0 := by
  have hu := (u_range (Amplify.sign hs) (Amplify.bounds hz hb hs).1 (Amplify.bounds hz hb hs).2).1
  have hv := (unpack D c z (Amplify.coord r z x) (Amplify.sign hs)
    (Amplify.argument hz hb hs).1 (Amplify.argument hz hb hs).2 i).2.2
  simp [Amplify.field,EulerRay.mass,NormalTrace.j,NormalTrace.u,time,n,hv,velocity,Fin.sum_univ_two,
    Amplify.reduce]
  field_simp
  ring

include hC in
theorem solves (hh : Law h) :
    Solves (g L hL) (planar D) (pulse r D z C h) t x := by
  let c := wave r z C t x
  have h₀ := Amplify.solves hz hb hs L hL D c t hh
  obtain ⟨ha,hb'⟩ := Amplify.argument hz hb hs
  refine ⟨⟨h₀.pde.drag,hh,?_,?_,?_⟩,?_,?_,fun _ => rfl,fun _ _ => Amplify.quiet _ _ _ _⟩
  · exact h₀.pde.mass_eq
  · intro i a
    have hm := h₀.pde.mom_eq i a
    simp only [Fintype.sum_option,Fintype.sum_unique,Amplify.patch,Amplify.gradient,Amplify.rest] at hm
    have ec := cancel hz hb hs D c (rate r z C t x) i
    fin_cases a <;>
      simp [Fintype.sum_option,pulse,addWave,Amplify.rest,Amplify.gradient] <;>
      simp [c] at hm ec <;> linarith only [hm,ec]
  · intro i
    have he := h₀.pde.energy_eq i
    have ec := congrArg (fun y => y*(field r D c z x i).v 1)
      (cancel hz hb hs D c (rate r z C t x) i)
    simp [Fintype.sum_option,Amplify.patch,Amplify.gradient,Amplify.rest,c] at he
    simp [Fintype.sum_option,pulse,addWave,Amplify.rest,Amplify.gradient]
    simp only [c] at ec
    linarith only [he,ec]
  · intro i
    exact varying (Q:=fun k _ => field r D k z x i) rfl (h₀.dt i)
      (time_wave hC t r z x) (Filter.Eventually.of_forall (fun _ =>
        shift (Amplify.sign hs) ha hb' D _ _ i))
  intro i
  have hx := h₀.dx i
  rw [Amplify.normal] at hx ⊢
  have ho : ∀ᶠ y in nhds x, 0 < z-Amplify.coord r z y ∧ z-Amplify.coord r z y < 1 :=
    (continuousAt_const.sub (Amplify.derivative hz hb hs).continuousAt) (Ioo_mem_nhds ha hb')
  exact varying (Q:=fun k y => field r D k z y i) rfl hx (space_wave hz hb hs hC t)
    (ho.mono fun _ hy => shift (Amplify.sign hs) hy.1 hy.2 D _ _ i)

include hC in
theorem spin (h : I → I → ℝ) (i : I) :
    Amplify.spin (pulse r D z C h) t x i =
      -(s i*√6)*Amplify.speed r z x - rate r z C t x / u r (Z r z x) := by
  have hl := (solves hz hb hs (fun _ => 0) (fun _ => le_rfl) D hC t
    (h:=fun _ _ => 0) ⟨fun _ _ => rfl,fun _ _ => le_rfl⟩).dx i
  have hv := (hl.vel_eq 1).deriv
  have hy : HasDerivAt (fun a => ((pulse r D z C h).lateral t x () a i).v 0) 0 0 :=
    hasDerivAt_const (0:ℝ) ((field r D (wave r z C t x) z x i).v 0)
  rw [Amplify.spin,hy.deriv,sub_zero]
  simpa [pulse,addWave,Amplify.gradient,stretch,rates,neg_div,sub_eq_add_neg] using hv

omit hz hb hs
theorem time_zero (C : ℝ → ℝ) (r z x : ℝ) (h : I → I → ℝ) :
    MovingPatch.differential (g L hL) (planar D) (pulse r D z C h) none t x = 0 := by
  simp [MovingPatch.differential,pulse,addWave,value,Amplify.rest,PhaseAffine.dot,
    MovingPatch.slot,time,Fin.sum_univ_two,mul_comm]
  rw [←sum_sub_distrib]
  apply sum_eq_zero
  intro i _
  ring

theorem side_zero (C : ℝ → ℝ) (r z x : ℝ) (h : I → I → ℝ) :
    MovingPatch.sideFlow (g L hL) (planar D) (pulse r D z C h) t x = 0 := by
  simp [MovingPatch.sideFlow,MovingPatch.differential,pulse,value,Amplify.rest,PhaseAffine.dot]

theorem work (C : ℝ → ℝ) (r z x : ℝ) (h : I → I → ℝ) :
    MovingPatch.work (g L hL) (planar D) (pulse r D z C h) t x =
      MovingPatch.work (g L hL) (planar D) (Amplify.patch r D (wave r z C t x) z h) t x := by
  simp [MovingPatch.work,EulerRay.compression,MovingPatch.slot,Amplify.normal,PhaseAffine.dot,
    Fin.sum_univ_two,Fintype.sum_option,Amplify.patch,Amplify.gradient,pulse,addWave,
    Amplify.rest,time,n]

open Slab Set
variable {a b l d : ℝ} (hh : Law h)
include hz hb
include hC hh in
theorem regular (ht : a ≤ b) (hx : l ≤ d) (inside : ∀ x ∈ Icc l d, Side r x) :
    Regular (g L hL) (planar D) (pulse r D z C h) a b l d := by
  have h₀ := AmplifySlab.regular hz hb L hL D 0 hh ht hx inside
  have hw : Smooth a b l d (MovingPatch.work (g L hL) (planar D) (pulse r D z C h)) := by
    apply h₀.pressure.congr
    intro p hp
    simp only [Function.uncurry,work,Amplify.work hz hb (inside p.2 hp.2)]
  have hd : Smooth a b l d (MovingPatch.drag (pulse r D z C h)) := by
    apply h₀.heating.congr
    intro p hp
    change MovingPatch.drag (Amplify.patch r D (wave r z C p.1 p.2) z h) p.1 p.2 =
      MovingPatch.drag (Amplify.patch r D 0 z h) p.1 p.2
    rw [Amplify.drag hz hb (inside _ hp.2),Amplify.drag hz hb (inside _ hp.2)]
  refine ⟨ht,hx,fun t _ x hp => solves hz hb (inside x hp) L hL D hC t hh,?_,?_,?_,?_,
    hw,hd,?_⟩
  · apply h₀.storage.congr
    intro p hp
    change MovingPatch.store (g L hL) (Amplify.patch r D (wave r z C p.1 p.2) z h) p.1 p.2 =
      MovingPatch.store (g L hL) (Amplify.patch r D 0 z h) p.1 p.2
    rw [Amplify.internal hz hb (inside _ hp.2),Amplify.internal hz hb (inside _ hp.2)]
  · apply h₀.flux.congr
    intro p hp
    change MovingPatch.current (g L hL) (planar D) (Amplify.patch r D (wave r z C p.1 p.2) z h) p.1 p.2 =
      MovingPatch.current (g L hL) (planar D) (Amplify.patch r D 0 z h) p.1 p.2
    rw [Amplify.current hz hb (inside _ hp.2),Amplify.current hz hb (inside _ hp.2)]
  · exact AmplifySlab.from_space (f:=fun _ => 0) (fun _ _ => continuousAt_const)
      (fun t x _ => time_zero L hL D t C r z x h)
  · apply (ContinuousOn.add hw hd).congr
    intro p hp
    have he := MovingPatch.smooth (solves hz hb (inside _ hp.2) L hL D hC p.1 hh)
    rw [time_zero,side_zero,zero_add,sub_zero] at he
    exact he
  exact AmplifySlab.from_space (f:=fun _ => 0) (fun _ _ => continuousAt_const)
    (fun t x _ => side_zero L hL D t C r z x h)

end Kasumi.Pulse
#print axioms Kasumi.Pulse.boost_aux
#print axioms Kasumi.Pulse.varying
#print axioms Kasumi.Pulse.shift
#print axioms Kasumi.Pulse.origin
#print axioms Kasumi.Pulse.dtau
#print axioms Kasumi.Pulse.time_wave
#print axioms Kasumi.Pulse.space_wave
#print axioms Kasumi.Pulse.cancel
#print axioms Kasumi.Pulse.solves
#print axioms Kasumi.Pulse.spin
#print axioms Kasumi.Pulse.time_zero
#print axioms Kasumi.Pulse.side_zero
#print axioms Kasumi.Pulse.work
#print axioms Kasumi.Pulse.regular
