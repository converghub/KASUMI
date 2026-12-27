import AllMach
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
One homogeneous phase, one equation of state on the two sides.
The pressure stored in Jump.Gas is P = p + pInf. Physical pressure p
may have either sign. No jump of volume fraction, surface traction
or mass transfer across the front is included. Entropy is per mass
and carries the phase heat capacity. Velocities are in local normal
and tangential coordinates.
-/
noncomputable section
namespace Kasumi.StiffPhase
open Jump Real

structure EOS where
  γ : ℝ
  pInf : ℝ
  q : ℝ
  cv : ℝ
  exponent : 1 < γ
  stiff : 0 ≤ pInf
  capacity : 0 < cv

variable (g : EOS) (a b : Gas) (D : ℝ)

def p := a.p - g.pInf
def e := HeatSplit.e g.γ a + g.pInf / a.ρ + g.q
def temp := HeatSplit.e g.γ a / g.cv
def s := g.cv * a.s g.γ
def E := a.ρ * e g a + a.ρ * (a.u^2 + a.v^2) / 2
def flux := (a.u-D)*E g a + p g a*a.u
def sound2 := g.γ * (p g a + g.pInf) / a.ρ
def mn2 := (a.u-D)^2 / sound2 g a

theorem effective : p g a + g.pInf = a.p := sub_add_cancel _ _
theorem positive : 0 < temp g a ∧ 0 < sound2 g a := by
  have hg := sub_pos.mpr g.exponent
  rw [sound2,effective]
  exact ⟨div_pos (div_pos a.pressure (mul_pos hg a.density)) g.capacity,
    div_pos (mul_pos (zero_lt_one.trans g.exponent) a.pressure) a.density⟩

theorem closure :
    p g a = (g.γ-1)*a.ρ*(e g a-g.q) - g.γ*g.pInf ∧
    e g a = g.cv*temp g a + g.pInf/a.ρ + g.q := by
  have hc := g.capacity
  have hg := sub_pos.mpr g.exponent
  have hr := a.density
  constructor
  · unfold p e HeatSplit.e
    field_simp
    ring
  · rw [e,temp,mul_div_cancel₀ _ hc.ne']

theorem energy : E g a = a.E g.γ + g.pInf + a.ρ*g.q := by
  have hr := a.density
  have hg := sub_pos.mpr g.exponent
  unfold E Gas.E e HeatSplit.e
  field_simp
  ring

theorem moving : flux g a D = a.work g.γ D - D*g.pInf + a.j D*g.q := by
  rw [flux,energy,p,Gas.j,Gas.work]
  ring

theorem mach_eq : mn2 g a D = a.mn2 g.γ D := by
  rw [mn2,sound2,effective,div_div_eq_mul_div,Gas.mn2,mul_comm _ a.ρ]

structure Balance : Prop where
  mass : a.j D = b.j D
  normal : a.j D*a.u + p g a = b.j D*b.u + p g b
  tangent : a.j D*a.v = b.j D*b.v
  energyFlux : flux g a D = flux g b D

/-- The constant energy offset in the moving flux cancels by mass conservation. -/
theorem equivalent : Balance g a b D ↔ RH g.γ D a b := by
  constructor
  · intro h
    have hn := h.normal
    unfold p at hn
    have he := h.energyFlux
    rw [moving,moving,h.mass] at he
    exact ⟨h.mass,by linarith only [hn],h.tangent,by linarith only [he]⟩
  intro h
  exact ⟨h.mass,by unfold p; linarith only [h.normal],h.tangent,
    by rw [moving,moving,h.energy,h.mass]⟩

def ratioP := (p g b + g.pInf)/(p g a + g.pInf)
def generated := g.cv * entropy g.γ (ratioP g a b)

theorem shock (h : Balance g a b D) (hp : p g a < p g b) :
    1 < mn2 g a D ∧ mn2 g b D < 1 ∧
    press g.γ (mn2 g a D) = ratioP g a b ∧
    s g b - s g a = generated g a b ∧ 0 < generated g a b ∧
    0 < |a.j D| *(s g b - s g a) := by
  have he := (equivalent g a b D).mp h
  have hx : a.p < b.p := by simpa [p] using hp
  obtain ⟨hu,hd,ht,_⟩ := Physics.strength g.exponent he hx
  have hs := Physics.shock g.exponent he hx
  have hr := (Physics.exact g.exponent he hx).2
  rw [mach_eq,mach_eq,generated,ratioP,effective,effective,s,s,←mul_sub]
  refine ⟨hu,hd,ht,by rw [hs],mul_pos g.capacity
    (ShockEntropy.positive g.exponent ((one_lt_div a.pressure).mpr hx)),?_⟩
  rw [mul_left_comm]
  exact mul_pos g.capacity hr

/-- σ is a dimensional entropy increment per unit mass in this phase. -/
def lift (σ r : ℝ) := HeatSplit.lift g.γ a (σ/g.cv) r + g.pInf/r + g.q
def reversible := lift g a 0 b.ρ - e g a
def irreversible (σ : ℝ) := lift g a σ b.ρ - lift g a 0 b.ρ
def densityError (n : Gas) (σ : ℝ) := lift g a σ n.ρ - lift g a σ b.ρ
def numerical (n : Gas) (σ : ℝ) := e g n - lift g a σ n.ρ

theorem at_state : lift g a (s g b - s g a) b.ρ = e g b := by
  rw [lift,s,s,←mul_sub,mul_div_cancel_left₀ _ g.capacity.ne',HeatSplit.state]
  rfl

theorem sign (n : Gas) (σ : ℝ) :
    (0 < numerical g a n σ ↔ σ < s g n - s g a) ∧
    (numerical g a n σ < 0 ↔ s g n - s g a < σ) ∧
    (numerical g a n σ = 0 ↔ s g n - s g a = σ) := by
  have he : numerical g a n σ = HeatSplit.numerical g.γ a n (σ/g.cv) := by
    unfold numerical e lift HeatSplit.numerical
    ring
  rw [he,s,s,←mul_sub]
  obtain ⟨h1,h2,h3⟩ := HeatSplit.sign (σ:=σ/g.cv) g.exponent a n
  rw [h1,h2,h3,div_lt_iff₀ g.capacity,lt_div_iff₀ g.capacity,eq_div_iff g.capacity.ne',
    mul_comm g.cv]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem split (n : Gas) {σ : ℝ} (hs : s g b - s g a = σ) :
    e g n - e g a =
      reversible g a b + irreversible g a b σ + densityError g a b n σ + numerical g a n σ ∧
    reversible g a b + irreversible g a b σ = e g b - e g a ∧
    densityError g a b n σ + numerical g a n σ = e g n - e g b ∧
    (0 < irreversible g a b σ ↔ 0 < σ) := by
  have hu : irreversible g a b σ = HeatSplit.physical g.γ a b (σ/g.cv) := by
    unfold irreversible lift HeatSplit.physical
    rw [zero_div]
    ring
  have hp : 0 < irreversible g a b σ ↔ 0 < σ := by
    rw [hu,HeatSplit.positive g.exponent,lt_div_iff₀ g.capacity,zero_mul]
  refine ⟨?_,?_,?_,hp⟩
  all_goals
    rw [←hs]
    simp only [reversible,irreversible,densityError,numerical]
    rw [at_state]
    ring

theorem diagnose (h : Balance g a b D) (hp : p g a < p g b) (n : Gas) :
    let σ := generated g a b
    0 < irreversible g a b σ ∧ numerical g a b σ = 0 ∧
    e g n - e g a =
      reversible g a b + irreversible g a b σ + densityError g a b n σ + numerical g a n σ ∧
    (0 < numerical g a n σ ↔ σ < s g n - s g a) ∧
    (numerical g a n σ < 0 ↔ s g n - s g a < σ) ∧
    (numerical g a n σ = 0 ↔ s g n - s g a = σ) := by
  obtain ⟨_,_,_,hs,hp',_⟩ := shock g a b D h hp
  obtain ⟨he,_,_,hh⟩ := split g a b n hs
  exact ⟨hh.mpr hp',(sign g a b _).2.2.mpr hs,he,sign g a n _⟩

/-- In a smooth leg, θ is local velocity divergence and Q is the signed
physical heating rate per mass after removing compression work. -/
theorem source {u : ℝ → Gas} {t θ Q : ℝ}
    (hr : HasDerivAt (fun r => (u r).ρ) (-(u t).ρ*θ) t)
    (he : HasDerivAt (fun r => e g (u r)) (Q-p g (u t)/(u t).ρ*θ) t) :
    HasDerivAt (fun r => s g (u r)) (Q/temp g (u t)) t := by
  have hid : (fun r => (g.γ-1)*((u r).ρ*(e g (u r)-g.q))-(g.γ-1)*g.pInf) =
      fun r => (u r).p := by
    funext r
    have h := (closure g (u r)).1
    unfold p at h
    linarith only [h]
  have hp := ((hr.mul (he.sub_const g.q)).const_mul (g.γ-1)).sub_const ((g.γ-1)*g.pInf)
  rw [hid] at hp
  have ha := (u t).density
  have hb := (u t).pressure
  have hg := sub_pos.mpr g.exponent
  have hc := g.capacity
  have hs := ((hp.log hb.ne').sub ((hr.log ha.ne').const_mul g.γ)).const_mul g.cv
  convert hs using 1
  dsimp only [temp,e,p,HeatSplit.e]
  field_simp
  ring

/-- This puts a constant-density exchange step on the same physical
entropy scale as the shock jump. -/
theorem fixed_density (hr : b.ρ = a.ρ) :
    e g b - e g a = g.cv*(temp g b - temp g a) ∧
    s g b - s g a = g.cv*log (temp g b/temp g a) := by
  have hg := sub_pos.mpr g.exponent
  have ha := a.density
  have hp := a.pressure
  have hc := g.capacity
  constructor
  · rw [(closure g a).2,(closure g b).2,hr]
    ring
  have hv : temp g b/temp g a = b.p/a.p := by
    simp only [temp,HeatSplit.e,hr]
    field_simp
  rw [hv,log_div b.pressure.ne' a.pressure.ne',s,s,Gas.s,Gas.s,hr]
  ring

/-- Using raw positive pressure ratios in a stiff liquid overstates
the physical generation, yielding apparent underheating even at the
true downstream state. -/
theorem false_cooling (h : Balance g a b D) (hp : p g a < p g b)
    (h0 : 0 < p g a) (hk : 0 < g.pInf) :
    let raw := g.cv * entropy g.γ (p g b / p g a)
    generated g a b < raw ∧ numerical g a b raw < 0 ∧
    numerical g a b (generated g a b) = 0 := by
  have ht : 1 < ratioP g a b :=
    (one_lt_div (add_pos h0 hk)).mpr (add_lt_add_right hp _)
  have hu : ratioP g a b < p g b / p g a := by
    rw [ratioP,div_lt_div_iff₀ (add_pos h0 hk) h0]
    linarith only [mul_pos hk (sub_pos.mpr hp)]
  have hs := (shock g a b D h hp).2.2.2.1
  have hx := mul_lt_mul_of_pos_left (ShockEntropy.strict g.exponent ht.le hu) g.capacity
  exact ⟨hx,(sign g a b _).2.1.mpr (hs.trans_lt hx),(sign g a b _).2.2.mpr hs⟩

/-- The stiffened Euler equations for fields uniform along the front. -/
def Euler (U : ℝ → ℝ → Gas) (x t : ℝ) : Prop :=
  Passage.Law (fun y r => (U y r).ρ) (fun y r => (U y r).ρ*(U y r).u) x t ∧
  Passage.Law (fun y r => (U y r).ρ*(U y r).u)
    (fun y r => (U y r).ρ*(U y r).u^2 + p g (U y r)) x t ∧
  Passage.Law (fun y r => (U y r).ρ*(U y r).v)
    (fun y r => (U y r).ρ*(U y r).v*(U y r).u) x t ∧
  Passage.Law (fun y r => E g (U y r))
    (fun y r => (E g (U y r) + p g (U y r))*(U y r).u) x t

theorem interior {U : ℝ → ℝ → Gas} {x t : ℝ} (h : Passage.Euler g.γ U x t) :
    Euler g U x t := by
  obtain ⟨hm,⟨rn,hn,fn'⟩,ht,⟨re,he,fe⟩⟩ := h
  refine ⟨hm,⟨rn,hn,?_⟩,ht,?_⟩
  · convert fn'.sub_const g.pInf using 1
    funext y
    unfold p
    ring
  obtain ⟨rm,hm',fm⟩ := hm
  refine ⟨re + rm*g.q,?_,?_⟩
  · convert (he.add_const g.pInf).add (hm'.mul_const g.q) using 1
    · funext r
      exact energy g (U x r)
    ring
  convert fe.add (fm.mul_const g.q) using 1
  funext y
  simp only [energy,p]
  ring

/-- Prescribe positive static upstream pressure, lab Mach, relative
normal Mach and curl at one event independently. The sound speed is
normalized to 1 at the inlet. Both branches satisfy the stiffened
Euler equations with physical pressure and physical total energy. -/
theorem crossing {P M N : ℝ} (hP : 0 < P) (hM : 0 ≤ M) (hN : 1 < N) (w : ℝ) :
    ∃ (l r : Gas) (d : ℝ) (A B : ℝ → ℝ → Gas),
      p g l = P ∧ p g l < p g r ∧ 0 < l.j d ∧ Balance g l r d ∧
      √((l.u^2+l.v^2)/sound2 g l) = M ∧ √(mn2 g l d) = N ∧
      A 0 0 = l ∧ B 0 0 = r ∧ Passage.curl A 0 0 = w ∧
      Passage.curl B 0 0 = r.ρ/l.ρ*w ∧
      (∀ x t, Euler g A x t ∧ Euler g B x t) ∧
      (∀ t, Balance g (A (d*t) t) (B (d*t) t) d) ∧
      ∀ t, s g (B (d*t) t) - s g (A (d*t) t) = g.cv*entropy g.γ (press g.γ (N^2)) := by
  have hp := add_pos_of_pos_of_nonneg hP g.stiff
  have hr := mul_pos (zero_lt_one.trans g.exponent) hp
  have hn := zero_lt_one.trans hN
  let l : Gas := ⟨g.γ*(P+g.pInf),P+g.pInf,M,0,hr,hp⟩
  let d := M-N
  have hc : sound2 g l = 1 := by rw [sound2,effective];exact div_self hr.ne'
  have hu : mn2 g l d = N^2 := by simp [mn2,hc,l,d]
  have hx : l.mn2 g.γ d = N^2 := (mach_eq g l d).symm.trans hu
  obtain ⟨r,h,hp'⟩ := AllMach.downstream g.exponent l (D:=d) (by rw [hx]; nlinarith only [hN])
  obtain ⟨F,hF,ha,hb,hw,hv⟩ := Passage.realize g.exponent h hp' 0 w
  simp only [mul_zero] at ha hb hw hv
  have hs := Passage.solution g.exponent h hp' hF
  refine ⟨l,r,d,_,_,by simp [p,l],sub_lt_sub_right hp' _,?_,(equivalent _ _ _ _).mpr h,
    ?_,by rw [hu,sqrt_sq hn.le],ha,hb,hw,hv,?_,?_,?_⟩
  · simpa [Gas.j,l,d] using mul_pos hr hn
  · simp [hc,l,Real.sqrt_sq hM]
  · exact fun x t => ⟨interior g ((hs t).1 x).1,interior g ((hs t).1 x).2⟩
  · exact fun t => (equivalent _ _ _ _).mpr (hs t).2.2.1
  intro t
  rw [s,s,←mul_sub,←hx,(hs t).2.2.2.2.2.1]

/-- Error in units of the downstream thermal energy, excluding the
density-dependent cold pressure and the reference energy offset. -/
theorem scaled_error (σ : ℝ) :
    numerical g a b σ =
      (1 - exp ((σ-(s g b-s g a))/g.cv)) * (g.cv * temp g b) := by
  have he : a.s g.γ + σ/g.cv + g.γ*log b.ρ =
      (σ-(s g b-s g a))/g.cv + log b.p := by
    have hc := g.capacity
    unfold s Gas.s
    field_simp
    ring
  rw [numerical,e,lift,HeatSplit.lift,he,exp_add,exp_log b.pressure,temp,
    mul_div_cancel₀ _ g.capacity.ne',HeatSplit.e]
  ring

theorem ratio_bound {T : ℝ} (ht : 0 < T) :
    ratio g.γ T < (g.γ+1)/(g.γ-1) := by
  have hg := sub_pos.mpr g.exponent
  have gp := zero_lt_one.trans g.exponent
  rw [ratio,div_lt_div_iff₀ (by positivity) hg]
  linarith only [gp]

/-- With pInf > 0 and unconstrained positive static inlet pressure,
arbitrarily large spurious underheating (relative to downstream
thermal energy) can occur even at fixed lab Mach, shock Mach and curl
when the raw static pressure ratio is substituted. All gas parameters
are fixed. This does not require any velocity or vorticity limit. -/
theorem unbounded (hk : 0 < g.pInf) {M N L : ℝ}
    (hM : 0 ≤ M) (hN : 1 < N) (hL : 0 ≤ L) (w : ℝ) :
    ∃ (l r : Gas) (d : ℝ) (A B : ℝ → ℝ → Gas),
      0 < p g l ∧ p g l < p g r ∧ 0 < l.j d ∧ Balance g l r d ∧
      √((l.u^2+l.v^2)/sound2 g l) = M ∧ √(mn2 g l d) = N ∧
      A 0 0 = l ∧ B 0 0 = r ∧ Passage.curl A 0 0 = w ∧
      Passage.curl B 0 0 = r.ρ/l.ρ*w ∧
      (∀ x t, Euler g A x t ∧ Euler g B x t) ∧
      (∀ t, Balance g (A (d*t) t) (B (d*t) t) d) ∧
      ratioP g l r = press g.γ (N^2) ∧
      numerical g l r (generated g l r) = 0 ∧
      numerical g l r (g.cv * entropy g.γ (p g r / p g l)) < -L * (g.cv * temp g r) := by
  have hg := zero_lt_one.trans g.exponent
  have hc := g.capacity
  let t := press g.γ (N^2)
  have ht : 1 < t := by
    unfold t press
    rw [one_lt_div (by positivity)]
    linarith only [mul_pos hg (show 0 < N^2-1 by nlinarith only [hN])]
  have ht' := zero_lt_one.trans ht
  let C := (g.γ+1)/(g.γ-1)
  let V := log (1+L)+entropy g.γ t+g.γ*log C
  let T := t+exp V
  let P := g.pInf*(t-1)/exp V
  have hT : 0 < T := add_pos ht' (exp_pos V)
  have hP : 0 < P := div_pos (mul_pos hk (sub_pos.mpr ht)) (exp_pos V)
  obtain ⟨l,r,d,A,B,hl,hp,hj,h,hm,hn,ha,hb,hw,hv,he,hf,_⟩ :=
    crossing g hP hM hN w
  have h0 : 0 < p g l := hl.symm ▸ hP
  have hx : mn2 g l d = N^2 := by
    have hnn : 0 ≤ mn2 g l d := div_nonneg (sq_nonneg _) (positive g l).2.le
    rw [←hn,sq_sqrt hnn]
  obtain ⟨_,_,hu,hs,_⟩ := shock g l r d h hp
  rw [hx] at hu
  have hrat : p g r / p g l = T := by
    have hh : p g r + g.pInf = t*(p g l + g.pInf) :=
      (div_eq_iff (add_pos h0 hk).ne').mp hu.symm
    have key : exp V * p g l = g.pInf*(t-1) := by
      rw [hl]
      exact mul_div_cancel₀ _ (exp_pos V).ne'
    rw [div_eq_iff h0.ne']
    unfold T
    linarith only [hh,key]
  have hlog : V < log T := by
    rw [← Real.exp_lt_exp,exp_log hT]
    exact lt_add_of_pos_left _ ht'
  have hbound := mul_lt_mul_of_pos_left
    (log_lt_log (density_ratio_pos g.exponent hT) (ratio_bound g hT)) hg
  have hcmp : log (1+L) < entropy g.γ T - entropy g.γ t := by
    change _ < g.γ*log C at hbound
    unfold V at hlog
    change _ < log T - g.γ*log (ratio g.γ T) - entropy g.γ t
    linarith only [hlog,hbound]
  refine ⟨l,r,d,A,B,h0,hp,hj,h,hm,hn,ha,hb,hw,hv,he,hf,hu.symm,
    (sign g l r _).2.2.mpr hs,?_⟩
  rw [hrat,scaled_error,hs,generated,←hu,←mul_sub,mul_div_cancel_left₀ _ hc.ne']
  apply mul_lt_mul_of_pos_right _ (mul_pos hc (positive g r).1)
  have hgt := Real.exp_lt_exp.mpr hcmp
  rw [exp_log (by positivity)] at hgt
  linarith only [hgt]

end Kasumi.StiffPhase
#print axioms Kasumi.StiffPhase.effective
#print axioms Kasumi.StiffPhase.positive
#print axioms Kasumi.StiffPhase.closure
#print axioms Kasumi.StiffPhase.energy
#print axioms Kasumi.StiffPhase.moving
#print axioms Kasumi.StiffPhase.mach_eq
#print axioms Kasumi.StiffPhase.equivalent
#print axioms Kasumi.StiffPhase.shock
#print axioms Kasumi.StiffPhase.at_state
#print axioms Kasumi.StiffPhase.sign
#print axioms Kasumi.StiffPhase.split
#print axioms Kasumi.StiffPhase.diagnose
#print axioms Kasumi.StiffPhase.source
#print axioms Kasumi.StiffPhase.fixed_density
#print axioms Kasumi.StiffPhase.false_cooling
#print axioms Kasumi.StiffPhase.interior
#print axioms Kasumi.StiffPhase.crossing
#print axioms Kasumi.StiffPhase.scaled_error
#print axioms Kasumi.StiffPhase.ratio_bound
#print axioms Kasumi.StiffPhase.unbounded
