import SlipLink
import MovingPatch
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A particular solution with a single constitutive drag law on both
sides. The contact coefficient of each active pair is the local effective
pressure of phase 0. The density and tangential slip profiles below are
essential to the amplification factor. It is not a universal shock law. -/
noncomputable section
namespace Kasumi.Amplify
open Real Finset SlipShock SlipLink PhaseDrag

def Side (r x : ℝ) := (r=1 ∧ x ≤ 0) ∨ (r= -1 ∧ 0 ≤ x)
def den (r z x : ℝ) := r*z + (1-r*z)*exp x
def Z (r z x : ℝ) := z/den r z x
def coord (r z x : ℝ) := z - Z r z x
def speed (r z x : ℝ) := Z r z x * (1-r*Z r z x)
def links (Q : I → NormalTrace.State A) (i l : I) := k 1 i l * (Q 0).p
def field (r D c z x : ℝ) := q r D c z (coord r z x)
def planar (D : ℝ) : MovingPatch.Frame A Unit :=
  ⟨fun _ => (n D).ν, fun _ => D, fun _ => 1,fun _ => ⟨![0,1],0⟩⟩
def rest : EulerRay.Rates A := ⟨0,0,0,0⟩
def gradient (r c z x : ℝ) : MovingPatch.Slots Unit → I → EulerRay.Rates A
  | some none => fun i => stretch (speed r z x) (rates r c z (coord r z x) i)
  | _ => fun _ => rest
def patch (r D c z : ℝ) (h : I → I → ℝ) : MovingPatch.Patch I A Unit where
  q := fun _ => field r D c z
  k := fun _ x => links (field r D c z x)
  h := fun _ _ => h
  r := fun _ => gradient r c z
  lateral := fun _ x _ _ => field r D c z x

variable {r z x : ℝ} (hz : 0 < z) (hb : z < 1) (hs : Side r x)

theorem sign (hs : Side r x) : r=1 ∨ r= -1 := hs.imp And.left And.left

theorem at_zero (r z : ℝ) : Z r z 0 = z := by simp [Z,den]
theorem base (r z : ℝ) : coord r z 0 = 0 := by rw [coord,at_zero,sub_self]
theorem reduce (r z x : ℝ) : z - coord r z x = Z r z x := by rw [coord,sub_sub_cancel]

include hz hb hs

theorem above : z < den r z x := by
  rcases hs with ⟨rfl,_⟩|⟨rfl,hx⟩
  · have h := mul_pos (sub_pos.mpr hb) (exp_pos x)
    rw [den,one_mul]
    linarith only [h]
  have h := mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr hx)
    (show 0 ≤ 1- -1*z by linarith only [hz])
  unfold den
  linarith only [hb,h]

theorem bounds : 0 < Z r z x ∧ Z r z x < 1 := by
  have he := above hz hb hs
  exact ⟨div_pos hz (hz.trans he),(div_lt_one (hz.trans he)).mpr he⟩

theorem argument : 0 < z-coord r z x ∧ z-coord r z x < 1 := by
  rw [reduce]
  exact bounds hz hb hs

theorem velocity_scale : 0 < speed r z x := by
  have h := bounds hz hb hs
  refine mul_pos h.1 ?_
  rcases sign hs with hh|hh <;> subst r <;> linarith only [h]

theorem derivative : HasDerivAt (coord r z) (speed r z x) x := by
  have hd : HasDerivAt (den r z) ((1-r*z)*exp x) x :=
    ((Real.hasDerivAt_exp x).const_mul (1-r*z)).const_add (r*z)
  have hp := hz.trans (above hz hb hs)
  convert (hasDerivAt_const x z).sub ((hasDerivAt_const x z).div hd hp.ne') using 1
  unfold speed Z
  field_simp
  unfold den
  ring

theorem constitutive (D c : ℝ) :
    links (field r D c z x) = resistance (speed r z x) (z-coord r z x) := by
  obtain ⟨ha,hc⟩ := argument hz hb hs
  have he := (unpack D c z (coord r z x) (sign hs) ha hc 0).2.1
  have hp : (field r D c z x 0).p = 1-r*Z r z x := by
    rw [field,he,eff,u,reduce]
    norm_num [j]
    ring
  have h := (bounds hz hb hs).1
  funext i l
  rw [links,hp,resistance,reduce,speed]
  have hq : k (Z r z x) i l = k 1 i l / Z r z x := by
    fin_cases i <;> fin_cases l <;> norm_num [k]
  rw [hq,←mul_assoc,div_mul_cancel₀ _ h.ne']

omit hz hb hs
theorem normal (D t : ℝ) : MovingPatch.normal (planar D) t = n D := by
  simp [MovingPatch.normal,planar,n]

theorem quiet (e : StiffPhase.EOS) (N : EulerRay.Axis A) (Q : NormalTrace.State A) (t : ℝ) :
    EulerRay.Along e N (fun _ => Q) t rest :=
  ⟨hasDerivAt_const _ _,fun _ => hasDerivAt_const _ _,hasDerivAt_const _ _,
    fun _ => hasDerivAt_const _ _⟩

variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (D c t : ℝ)
  {h : I → I → ℝ} (hh : Law h)
include hz hb hs

theorem solves (hh : Law h) :
    MovingPatch.Solves (g L hL) (planar D) (patch r D c z h) t x := by
  obtain ⟨ha,hc⟩ := argument hz hb hs
  have hp := scaled_coupling L hL D c z (coord r z x) (velocity_scale hz hb hs)
    (sign hs) ha hc hh
  have hk : (patch r D c z h).k t x = resistance (speed r z x) (z-coord r z x) :=
    constitutive hz hb hs D c
  refine ⟨?_,fun i => quiet _ _ _ _,?_,fun _ => rfl,fun _ _ => quiet _ _ _ _⟩
  · rw [hk]
    refine ⟨hp.drag,hh,fun i => ?_,fun i a => ?_,fun i => ?_⟩
    · simp [Fintype.sum_option,patch,gradient,rest,stretch,rates]
    · have hm := hp.mom_eq i a
      simp only [Fintype.sum_unique] at hm
      simpa [Fintype.sum_option,patch,gradient,rest,field] using hm
    have he := hp.energy_eq i
    simp only [Fintype.sum_unique] at he
    simpa [Fintype.sum_option,patch,gradient,rest,field] using he
  intro i
  rw [normal]
  exact reparam L hL D c z x (derivative hz hb hs) (sign hs) ha hc i

theorem drag (h : I → I → ℝ) :
    MovingPatch.drag (patch r D c z h) t x = 12 * Z r z x * speed r z x := by
  obtain ⟨ha,hc⟩ := argument hz hb hs
  have he := friction D c z (coord r z x) (sign hs) ha hc
  simp only [MovingPatch.drag,patch,constitutive hz hb hs D c,EulerRay.friction,scaled_heat,
    ←sum_mul]
  rw [field,←reduce,show (∑ i, heat _ _ i) = _ from he]

theorem work (h : I → I → ℝ) :
    MovingPatch.work (g L hL) (planar D) (patch r D c z h) t x =
      r * (4*(1-r*Z r z x) - ∑ i,L i) * speed r z x := by
  obtain ⟨ha,hc⟩ := argument hz hb hs
  have hp (i : I) := (unpack D c z (coord r z x) (sign hs) ha hc i).2.1
  simp [MovingPatch.work,EulerRay.compression,FrontHeat.p,PhaseAffine.dot,Fin.sum_univ_three,
    Fin.sum_univ_two,Fintype.sum_option,patch,gradient,rest,stretch,rates,
    MovingPatch.slot,normal,n,field,hp,g,eff,j,u,reduce]
  ring

theorem internal (h : I → I → ℝ) :
    MovingPatch.store (g L hL) (patch r D c z h) t x =
      4*(1-r*Z r z x) + ∑ i,L i := by
  obtain ⟨ha,hc⟩ := argument hz hb hs
  have hp (i : I) := (unpack D c z (coord r z x) (sign hs) ha hc i).2.1
  simp [MovingPatch.store,EulerRay.totalU,FrontHeat.U,patch,field,hp,g,eff,j,u,
    Fin.sum_univ_three,reduce]
  ring

theorem current (h : I → I → ℝ) :
    MovingPatch.current (g L hL) (planar D) (patch r D c z h) t x =
      (2+r*Z r z x) * (4*(1-r*Z r z x) + ∑ i,L i) := by
  obtain ⟨ha,hc⟩ := argument hz hb hs
  have hp (i : I) := (unpack D c z (coord r z x) (sign hs) ha hc i).2.1
  have hv (i : I) := (unpack D c z (coord r z x) (sign hs) ha hc i).2.2
  simp [MovingPatch.current,EulerRay.densityFlux,EulerRay.inside,FrontHeat.flux,FrontHeat.U,
    NormalTrace.u,normal,n,patch,field,hp,hv,g,eff,j,u,velocity,
    Fin.sum_univ_three,Fin.sum_univ_two,reduce]
  ring

omit hs

theorem face (h : I → I → ℝ) :
    MovingPatch.Interface (g L hL) (planar D) (patch 1 D c z h) (patch (-1) D c z h) t 0 := by
  refine ⟨one_pos,fun i => Or.inl ?_⟩
  simp only [patch,field,base]
  exact admissible L hL D c z hz hb i

omit hz hb

def spin (W : MovingPatch.Patch I A Unit) (t x : ℝ) (i : I) :=
  deriv (fun a => (W.q t a i).v 1) x - deriv (fun a => (W.lateral t x () a i).v 0) 0

def gain (z : ℝ) := (1+z)/(1-z)

include hz hb
theorem vorticity (hs : Side r x) (h : I → I → ℝ) (i : I) :
    spin (patch r D c z h) t x i = -(s i*√6)*speed r z x := by
  obtain ⟨ha,hc⟩ := argument hz hb hs
  have hx := (reparam (fun _ => 0) (fun _ => le_rfl) D c z x
    (derivative hz hb hs) (sign hs) ha hc i).vel_eq 1
  have hy : HasDerivAt (fun a => ((patch r D c z h).lateral t x () a i).v 0) 0 0 :=
    hasDerivAt_const (0:ℝ) ((field r D c z x i).v 0)
  rw [spin,hy.deriv,sub_zero]
  exact hx.deriv

theorem gain_gt : 1 < gain z := (one_lt_div (sub_pos.mpr hb)).mpr (by linarith only [hz])

theorem gain_mach {N : ℝ} (hn : rel2 1 z 0 = N^2) : gain z = (4*N^2-1)/3 := by
  rw [←hn,relative (.inl rfl) hz hb,u,one_mul,show 3-(2+z) = 1-z by ring,gain]
  have h := sub_pos.mpr hb
  field_simp
  ring

theorem gain_pressure (i : I) :
    (field (-1) D c z 0 i).p = gain z * (field 1 D c z 0 i).p := by
  have ha : 0 < z-0 := by simpa
  have hc : z-0 < 1 := by simpa
  rw [field,field,base,base,(unpack D c z 0 (.inr rfl) ha hc i).2.1,
    (unpack D c z 0 (.inl rfl) ha hc i).2.1,eff,eff,u,u,gain]
  have hp := sub_pos.mpr hb
  field_simp
  ring

theorem density_jump (i : I) :
    (field (-1) D c z 0 i).ρ = (2+z)/(2-z) * (field 1 D c z 0 i).ρ := by
  have ha : 0 < z-0 := by simpa
  have hc : z-0 < 1 := by simpa
  rw [field,field,base,base,(unpack D c z 0 (.inr rfl) ha hc i).1,
    (unpack D c z 0 (.inl rfl) ha hc i).1,rho,rho,u,u,sub_zero,one_mul,neg_one_mul,
    ←sub_eq_add_neg]
  have hp : 0 < 2 + z := by linarith only [hz]
  have hq : 0 < 2 - z := by linarith only [hb]
  field_simp; ring

theorem slip (hs : Side r x) :
    dist2 (EulerRay.vel (field r D c z x)) 0 1 = 6*(Z r z x)^2 ∧
    dist2 (EulerRay.vel (field r D c z x)) 1 2 = 6*(Z r z x)^2 := by
  obtain ⟨ha,hc⟩ := argument hz hb hs
  rw [field,speeds D c z _ (sign hs) ha hc,reduce]
  norm_num [dist2,velocity,v,s,SlipShock.final_coord,Fin.sum_univ_two,mul_pow,Real.sq_sqrt]

omit hz in
theorem gain_speed : speed (-1) z 0 = gain z * speed 1 z 0 := by
  rw [speed,speed,at_zero,at_zero,gain]
  have h := sub_pos.mpr hb
  field_simp
  ring

theorem gain_spin (h : I → I → ℝ) (i : I) :
    spin (patch (-1) D c z h) t 0 i = gain z * spin (patch 1 D c z h) t 0 i := by
  rw [vorticity hz hb D c t (.inr ⟨rfl,le_rfl⟩),vorticity hz hb D c t (.inl ⟨rfl,le_rfl⟩),
    gain_speed hb]
  ring

theorem phase_heat (hs : Side r x) (i : I) :
    heat (EulerRay.vel (field r D c z x)) (links (field r D c z x)) i =
      3*j i*Z r z x*speed r z x := by
  obtain ⟨ha,hc⟩ := argument hz hb hs
  rw [constitutive hz hb hs,scaled_heat,field,speeds D c z _ (sign hs) ha hc,
    SlipShock.heating r D c ha,reduce]

theorem gain_heat (i : I) :
    heat (EulerRay.vel (field (-1) D c z 0)) (links (field (-1) D c z 0)) i =
      gain z * heat (EulerRay.vel (field 1 D c z 0)) (links (field 1 D c z 0)) i := by
  rw [phase_heat hz hb D c (.inr ⟨rfl,le_rfl⟩),phase_heat hz hb D c (.inl ⟨rfl,le_rfl⟩),
    at_zero,at_zero,gain_speed hb]
  ring

theorem gain_total (h : I → I → ℝ) :
    MovingPatch.drag (patch (-1) D c z h) t 0 =
      gain z * MovingPatch.drag (patch 1 D c z h) t 0 := by
  rw [drag hz hb (.inr ⟨rfl,le_rfl⟩),drag hz hb (.inl ⟨rfl,le_rfl⟩),
    at_zero,at_zero,gain_speed hb]
  ring

theorem strict (h : I → I → ℝ) :
    0 < |spin (patch 1 D c z h) t 0 0| ∧
    |spin (patch 1 D c z h) t 0 0| < |spin (patch (-1) D c z h) t 0 0| ∧
    0 < MovingPatch.drag (patch 1 D c z h) t 0 ∧
    MovingPatch.drag (patch 1 D c z h) t 0 < MovingPatch.drag (patch (-1) D c z h) t 0 := by
  have hg := gain_gt hz hb
  have hu := velocity_scale hz hb (r:=1) (x:=0) (.inl ⟨rfl,le_rfl⟩)
  have ha : 0 < |spin (patch 1 D c z h) t 0 0| := by
    rw [vorticity hz hb D c t (.inl ⟨rfl,le_rfl⟩),abs_mul,abs_neg,abs_of_pos hu]
    simp only [s,Matrix.cons_val_zero,one_mul]
    positivity
  have hd : 0 < MovingPatch.drag (patch 1 D c z h) t 0 := by
    rw [drag hz hb (.inl ⟨rfl,le_rfl⟩),at_zero]
    positivity
  rw [gain_spin hz hb,gain_total hz hb,abs_mul,abs_of_pos (zero_lt_one.trans hg)]
  exact ⟨ha,lt_mul_of_one_lt_left ha hg,hd,lt_mul_of_one_lt_left hd hg⟩
end Kasumi.Amplify
#print axioms Kasumi.Amplify.sign
#print axioms Kasumi.Amplify.at_zero
#print axioms Kasumi.Amplify.base
#print axioms Kasumi.Amplify.reduce
#print axioms Kasumi.Amplify.above
#print axioms Kasumi.Amplify.bounds
#print axioms Kasumi.Amplify.argument
#print axioms Kasumi.Amplify.velocity_scale
#print axioms Kasumi.Amplify.derivative
#print axioms Kasumi.Amplify.constitutive
#print axioms Kasumi.Amplify.normal
#print axioms Kasumi.Amplify.quiet
#print axioms Kasumi.Amplify.solves
#print axioms Kasumi.Amplify.drag
#print axioms Kasumi.Amplify.work
#print axioms Kasumi.Amplify.internal
#print axioms Kasumi.Amplify.current
#print axioms Kasumi.Amplify.face
#print axioms Kasumi.Amplify.vorticity
#print axioms Kasumi.Amplify.gain_gt
#print axioms Kasumi.Amplify.gain_mach
#print axioms Kasumi.Amplify.gain_pressure
#print axioms Kasumi.Amplify.density_jump
#print axioms Kasumi.Amplify.slip
#print axioms Kasumi.Amplify.gain_speed
#print axioms Kasumi.Amplify.gain_spin
#print axioms Kasumi.Amplify.phase_heat
#print axioms Kasumi.Amplify.gain_heat
#print axioms Kasumi.Amplify.gain_total
#print axioms Kasumi.Amplify.strict
