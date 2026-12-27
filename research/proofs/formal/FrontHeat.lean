import StiffPhase
import NormalTrace
import Mathlib.Algebra.BigOperators.Fin

/-! Traces on a moving hypersurface, in any finite space dimension.
Pressure in State is effective pressure. All conservative fluxes use
the physical pressure. Internal energy includes the reference term.
The phase parameters are fixed across this face. -/
noncomputable section
namespace Kasumi.FrontHeat
open NormalTrace Finset
open StiffPhase (EOS)
variable {A : Type*} [Fintype A]

def p (g : EOS) (a : State A) := a.p - g.pInf
def U (g : EOS) (a : State A) := a.p/(g.γ-1) + g.pInf + a.ρ*g.q
def E (g : EOS) (a : State A) := U g a + a.ρ*(∑ i, a.v i^2)/2

def flux (g : EOS) (ν : A → ℝ) (D : ℝ) (a : State A) := (u ν a-D)*U g a

structure RH (g : EOS) (ν : A → ℝ) (D : ℝ) (a b : State A) : Prop where
  mass : j ν D a = j ν D b
  momentum : ∀ i, j ν D a*a.v i + p g a*ν i = j ν D b*b.v i + p g b*ν i
  energyFlux : (u ν a-D)*E g a + p g a*u ν a =
    (u ν b-D)*E g b + p g b*u ν b

def Admissible (g : EOS) (ν : A → ℝ) (D : ℝ) (a b : State A) : Prop :=
  RH g ν D a b ∧ (∑ i, ν i^2) = 1 ∧
  ((a.p < b.p ∧ 0 < j ν D a) ∨ (a.p = b.p ∧ (a.ρ = b.ρ ∨ j ν D a = 0)))

def rev (g : EOS) (ν : A → ℝ) (D : ℝ) (a b : State A) :=
  j ν D a * StiffPhase.reversible g (localState ν a) (localState ν b)

def shock (g : EOS) (ν : A → ℝ) (D : ℝ) (a b : State A) :=
  j ν D a * StiffPhase.irreversible g (localState ν a) (localState ν b)
    (StiffPhase.generated g (localState ν a) (localState ν b))

def entropyFlux (g : EOS) (ν : A → ℝ) (D : ℝ) (a : State A) :=
  j ν D a * StiffPhase.s g (localState ν a)

variable {g : EOS} {ν : A → ℝ} {D : ℝ} {a b : State A}

theorem move (g : EOS) (ν : A → ℝ) (D : ℝ) (a : State A) :
    (u ν a-D)*E g a + p g a*u ν a =
    (u ν a-D)*energy g.γ a + a.p*u ν a - D*g.pInf + j ν D a*g.q := by
  unfold E U p energy j
  ring

theorem equivalent : RH g ν D a b ↔ Conservation ν g.γ D a b := by
  constructor
  · intro h
    refine ⟨h.mass, fun i => ?_, ?_⟩
    · have ht := h.momentum i
      unfold p at ht
      linarith only [ht]
    have he := h.energyFlux
    rw [move,move,h.mass] at he
    linarith only [he]
  intro h
  refine ⟨h.mass,fun i => ?_,?_⟩
  · unfold p
    linarith only [h.momentum i]
  rw [move,move,h.mass,h.energyFlux]

theorem identity (g : EOS) (ν : A → ℝ) (D : ℝ) (a : State A) :
    flux g ν D a = j ν D a * StiffPhase.e g (localState ν a) := by
  have hg := sub_pos.mpr g.exponent
  have hr := a.density
  simp only [flux,U,j,StiffPhase.e,localState,HeatSplit.e]
  field_simp
  ring

theorem equal_pressure (h : RH g ν D a b) (hp : a.p = b.p) :
    a.ρ = b.ρ ∨ j ν D a = 0 := by
  by_cases hz : j ν D a = 0
  · exact Or.inr hz
  left
  have hv : a.v = b.v := by
    funext i
    have hi := h.momentum i
    unfold p at hi
    rw [←h.mass,hp] at hi
    exact mul_left_cancel₀ hz (add_right_cancel hi)
  have he : u ν a = u ν b := by rw [u,u,hv]
  have hm := h.mass
  unfold j at hm hz
  rw [←he] at hm
  exact mul_right_cancel₀ (right_ne_zero_of_mul hz) hm

theorem null (h : RH g ν D a b) (hp : a.p = b.p) :
    flux g ν D b = flux g ν D a ∧ rev g ν D a b = 0 ∧ shock g ν D a b = 0 ∧
    entropyFlux g ν D b = entropyFlux g ν D a := by
  rw [identity,identity,rev,shock,entropyFlux,entropyFlux,←h.mass]
  rcases equal_pressure h hp with hr|hz
  · have he : StiffPhase.e g (localState ν a) = StiffPhase.e g (localState ν b) := by
      simp only [StiffPhase.e,localState,HeatSplit.e,hp,hr]
    have hs : StiffPhase.s g (localState ν b) - StiffPhase.s g (localState ν a) = 0 := by
      simp only [StiffPhase.s,Jump.Gas.s,localState,hp,hr,sub_self]
    have hl := StiffPhase.at_state g (localState ν a) (localState ν b)
    rw [hs] at hl
    have hu : StiffPhase.generated g (localState ν a) (localState ν b) = 0 := by
      rw [StiffPhase.generated,StiffPhase.ratioP,StiffPhase.effective,StiffPhase.effective]
      change g.cv * Jump.entropy g.γ (b.p/a.p) = 0
      rw [hp,div_self b.pressure.ne',Jump.entropy,Jump.ratio]
      have hg := g.exponent
      rw [show (g.γ+1)*1+(g.γ-1) = (g.γ-1)*1+(g.γ+1) by ring,
        div_self (by linarith only [hg] : (g.γ-1)*1+(g.γ+1) ≠ 0)]
      simp
    rw [StiffPhase.reversible,hu,StiffPhase.irreversible,hl,he,sub_eq_zero.mp hs]
    simp
  simp [hz]

theorem compress (hn : (∑ i, ν i^2) = 1) (h : RH g ν D a b)
    (hp : a.p < b.p) (hj : 0 < j ν D a) :
    flux g ν D b - flux g ν D a = rev g ν D a b + shock g ν D a b ∧
    0 < shock g ν D a b ∧ 1 < a.ρ * (u ν a-D)^2 / (g.γ*a.p) ∧
    b.ρ * (u ν b-D)^2 / (g.γ*b.p) < 1 ∧ tang ν a = tang ν b ∧
    entropyFlux g ν D b - entropyFlux g ν D a =
      j ν D a * (g.cv * Jump.entropy g.γ (b.p/a.p)) ∧
    0 < entropyFlux g ν D b - entropyFlux g ν D a := by
  obtain ⟨ht,hh⟩ := NormalTrace.reduce ν hn (equivalent.mp h) hp
  obtain ⟨ha,hb,_,_⟩ := Physics.strength g.exponent hh hp
  have he := (StiffPhase.equivalent g _ _ _).mpr hh
  obtain ⟨_,_,_,hs,hs',_⟩ := StiffPhase.shock g _ _ _ he (sub_lt_sub_right hp _)
  obtain ⟨_,hsum,_,hi⟩ := StiffPhase.split g _ _ (localState ν b) hs
  refine ⟨?_,mul_pos hj (hi.mpr hs'),ha,hb,ht,?_,?_⟩
  · rw [identity,identity,←h.mass,rev,shock,←mul_sub,←mul_add,hsum]
  · rw [entropyFlux,entropyFlux,←h.mass,←mul_sub,hs,StiffPhase.generated,
      StiffPhase.ratioP,StiffPhase.effective,StiffPhase.effective]
    rfl
  rw [entropyFlux,entropyFlux,←h.mass,←mul_sub,hs]
  exact mul_pos hj hs'

theorem split (h : Admissible g ν D a b) :
    flux g ν D b - flux g ν D a = rev g ν D a b + shock g ν D a b ∧
    0 ≤ shock g ν D a b := by
  obtain ⟨h,hn,⟨hp,hj⟩|⟨hp,_⟩⟩ := h
  · have hs := compress hn h hp hj
    exact ⟨hs.1,hs.2.1.le⟩
  obtain ⟨he,hr,hs,_⟩ := null h hp
  simp only [he,hr,hs,sub_self,add_zero,le_refl,and_self]

theorem strict_iff (h : Admissible g ν D a b) :
    (0 < shock g ν D a b ↔ a.p < b.p) ∧
    (0 < entropyFlux g ν D b - entropyFlux g ν D a ↔ a.p < b.p) := by
  obtain ⟨h,hn,⟨hp,hj⟩|⟨hp,_⟩⟩ := h
  · have hs := (compress hn h hp hj).2
    exact ⟨iff_of_true hs.1 hp,iff_of_true hs.2.2.2.2.2 hp⟩
  obtain ⟨_,_,hs,he⟩ := null h hp
  simp [hs,he,hp]

/-- A single normal can be used for every phase. Upstream is selected
independently per phase according to its pressure ordering. -/
def Oriented (g : EOS) (ν : A → ℝ) (D : ℝ) (a b : State A) :=
  Admissible g ν D a b ∨ Admissible g (-ν) (-D) b a

def revBoth (g : EOS) (ν : A → ℝ) (D : ℝ) (a b : State A) :=
  if a.p ≤ b.p then rev g ν D a b else rev g (-ν) (-D) b a

def shockBoth (g : EOS) (ν : A → ℝ) (D : ℝ) (a b : State A) :=
  if a.p ≤ b.p then shock g ν D a b else shock g (-ν) (-D) b a

theorem reverse_u (ν : A → ℝ) (a : State A) : u (-ν) a = -u ν a := by
  simp [u,sum_neg_distrib]

theorem reverse_j (ν : A → ℝ) (D : ℝ) (a : State A) : j (-ν) (-D) a = -j ν D a := by
  rw [j,j,reverse_u]
  ring

theorem reverse_rh (h : RH g ν D a b) : RH g (-ν) (-D) b a := by
  refine ⟨by rw [reverse_j,reverse_j,h.mass],fun i => ?_,?_⟩
  · rw [reverse_j,reverse_j,Pi.neg_apply]
    linarith only [h.momentum i]
  rw [reverse_u,reverse_u]
  linarith only [h.energyFlux]

theorem reverse_entropy (g : EOS) (ν : A → ℝ) (D : ℝ) (a b : State A) :
    entropyFlux g (-ν) (-D) a - entropyFlux g (-ν) (-D) b =
      entropyFlux g ν D b - entropyFlux g ν D a := by
  simp only [entropyFlux,reverse_j,StiffPhase.s,Jump.Gas.s,localState]
  ring

theorem entropy_nonneg (h : Admissible g ν D a b) :
    0 ≤ entropyFlux g ν D b - entropyFlux g ν D a := by
  obtain ⟨h,hn,⟨hp,hj⟩|⟨hp,_⟩⟩ := h
  · exact (compress hn h hp hj).2.2.2.2.2.2.le
  rw [(null h hp).2.2.2,sub_self]

theorem direction (h : RH g ν D a b) (hn : (∑ i, ν i^2) = 1)
    (hp : a.p ≤ b.p) (he : 0 ≤ entropyFlux g ν D b - entropyFlux g ν D a) :
    Admissible g ν D a b := by
  refine ⟨h,hn,?_⟩
  rcases hp.eq_or_lt with heq|hp
  · exact Or.inr ⟨heq,equal_pressure h heq⟩
  left
  refine ⟨hp,?_⟩
  have hc := equivalent.mp h
  have hh := (NormalTrace.reduce ν hn hc hp).2
  have hs : 0 < StiffPhase.s g (localState ν b) - StiffPhase.s g (localState ν a) := by
    rw [StiffPhase.s,StiffPhase.s,←mul_sub,Physics.shock g.exponent hh hp]
    exact mul_pos g.capacity (ShockEntropy.positive g.exponent ((one_lt_div a.pressure).mpr hp))
  rw [entropyFlux,entropyFlux,←h.mass,←mul_sub] at he
  have hhj : j ν D a ≠ 0 := (Hugoniot.derive g.exponent hh hp).1
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left he hs) hhj.symm

/-- Across a common moving face, a phasewise entropy inequality picks the
physical direction, even when other phases cross the other way. -/
theorem admissibility :
    Oriented g ν D a b ↔ RH g ν D a b ∧ (∑ i, ν i^2) = 1 ∧
      0 ≤ entropyFlux g ν D b - entropyFlux g ν D a := by
  constructor
  · rintro (h|h)
    · exact ⟨h.1,h.2.1,entropy_nonneg h⟩
    refine ⟨?_,?_,?_⟩
    · simpa only [neg_neg] using reverse_rh h.1
    · simpa only [Pi.neg_apply,neg_sq] using h.2.1
    simpa only [reverse_entropy] using entropy_nonneg h
  rintro ⟨h,hn,he⟩
  rcases le_total a.p b.p with hp|hp
  · exact Or.inl (direction h hn hp he)
  exact Or.inr (direction (reverse_rh h) (by simpa only [Pi.neg_apply,neg_sq] using hn)
    hp (by rwa [reverse_entropy]))

theorem splitBoth (h : Oriented g ν D a b) :
    flux g ν D b - flux g ν D a = revBoth g ν D a b + shockBoth g ν D a b ∧
    0 ≤ shockBoth g ν D a b := by
  obtain ⟨hr,hn,he⟩ := admissibility.mp h
  by_cases hp : a.p ≤ b.p
  · rw [revBoth,shockBoth,if_pos hp,if_pos hp]
    exact split (direction hr hn hp he)
  rw [revBoth,shockBoth,if_neg hp,if_neg hp]
  have hs := split (direction (reverse_rh hr) (by simpa only [Pi.neg_apply,neg_sq] using hn)
    (le_of_not_ge hp) (by rwa [reverse_entropy]))
  refine ⟨?_,hs.2⟩
  rw [←hs.1,flux,flux,flux,flux,reverse_u,reverse_u]
  ring

theorem strictBoth (h : Oriented g ν D a b) :
    0 < shockBoth g ν D a b ↔ a.p ≠ b.p := by
  obtain ⟨hr,hn,he⟩ := admissibility.mp h
  by_cases hp : a.p ≤ b.p
  · rw [shockBoth,if_pos hp,(strict_iff (direction hr hn hp he)).1]
    exact ⟨fun hs => hs.ne,fun hs => lt_of_le_of_ne hp hs⟩
  rw [shockBoth,if_neg hp]
  have hh := direction (reverse_rh hr) (by simpa only [Pi.neg_apply,neg_sq] using hn)
    (le_of_not_ge hp) (by rwa [reverse_entropy])
  exact iff_of_true ((strict_iff hh).1.mpr (lt_of_not_ge hp)) (lt_of_not_ge hp).ne'

/-- The same boost vector can be applied to all phases at the face. -/
def boost (c : A → ℝ) (a : State A) : State A := { a with v := fun i => a.v i + c i }

def speed (ν c : A → ℝ) (D : ℝ) := D + ∑ i, ν i*c i

def mach (g : EOS) (a : State A) :=
  Real.sqrt (a.ρ * (∑ i, a.v i^2) / (g.γ*a.p))

theorem rest_shift (ν c : A → ℝ) (D : ℝ) (a : State A) :
    u ν (boost c a) - speed ν c D = u ν a - D := by
  simp only [u,speed,boost,mul_add,sum_add_distrib,add_sub_add_right_eq_sub]

theorem mass_shift (ν c : A → ℝ) (D : ℝ) (a : State A) :
    j ν (speed ν c D) (boost c a) = j ν D a := by
  rw [j,rest_shift]
  rfl

theorem power_shift (g : EOS) (ν c : A → ℝ) (D : ℝ) (a : State A) :
    (u ν (boost c a) - speed ν c D)*E g (boost c a) + p g (boost c a)*u ν (boost c a) =
    (u ν a-D)*E g a + p g a*u ν a +
      (∑ i, c i*(j ν D a*a.v i+p g a*ν i)) + j ν D a*(∑ i, c i^2)/2 := by
  have hv : u ν (boost c a) = u ν a + ∑ i, ν i*c i := by
    simp only [u,boost,mul_add,sum_add_distrib]
  have hq : (∑ i, (boost c a).v i^2) =
      (∑ i, a.v i^2) + 2*(∑ i, c i*a.v i) + ∑ i, c i^2 := by
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [boost]
    ring
  have hw : (∑ i, c i*(j ν D a*a.v i+p g a*ν i)) =
      j ν D a*(∑ i, c i*a.v i)+p g a*(∑ i, ν i*c i) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [rest_shift,hv,E,E,hq,hw,j,show p g (boost c a) = p g a from rfl,
    show U g (boost c a) = U g a from rfl,show (boost c a).ρ = a.ρ from rfl]
  ring

theorem boosted_rh (h : RH g ν D a b) (c : A → ℝ) :
    RH g ν (speed ν c D) (boost c a) (boost c b) := by
  refine ⟨by rw [mass_shift,mass_shift,h.mass],fun i => ?_,?_⟩
  · rw [mass_shift,mass_shift]
    change j ν D a*(a.v i+c i)+p g a*ν i = j ν D b*(b.v i+c i)+p g b*ν i
    rw [mul_add,mul_add,add_right_comm,add_right_comm _ (j ν D b*c i),h.momentum,h.mass]
  rw [power_shift,power_shift,h.energyFlux]
  simp only [h.momentum]
  rw [h.mass]

theorem boosted (h : Oriented g ν D a b) (c : A → ℝ) :
    Oriented g ν (speed ν c D) (boost c a) (boost c b) ∧
    flux g ν (speed ν c D) (boost c a) = flux g ν D a ∧
    flux g ν (speed ν c D) (boost c b) = flux g ν D b ∧
    revBoth g ν (speed ν c D) (boost c a) (boost c b) = revBoth g ν D a b ∧
    shockBoth g ν (speed ν c D) (boost c a) (boost c b) = shockBoth g ν D a b := by
  obtain ⟨hr,hn,he⟩ := admissibility.mp h
  refine ⟨admissibility.mpr ⟨boosted_rh hr c,hn,?_⟩,?_,?_,?_,?_⟩
  · rw [entropyFlux,entropyFlux,mass_shift,mass_shift]
    exact he
  · rw [flux,rest_shift]
    rfl
  · rw [flux,rest_shift]
    rfl
  · simp only [revBoth,rev,reverse_j,mass_shift]
    rfl
  simp only [shockBoth,shock,reverse_j,mass_shift]
  rfl

/-- Select a frame for any specified laboratory Mach at one state. -/
theorem prescribe (g : EOS) (a : State A) (hn : (∑ i, ν i^2) = 1)
    {M : ℝ} (hm : 0 ≤ M) : ∃ c : A → ℝ, mach g (boost c a) = M := by
  let x := M*Real.sqrt (g.γ*a.p/a.ρ)
  let c := fun i => x*ν i-a.v i
  have hg := zero_lt_one.trans g.exponent
  have hp := a.pressure
  have hr := a.density
  have hs : (∑ i, (boost c a).v i^2) = x^2 := by
    simp only [boost,c,add_sub_cancel,mul_pow,←mul_sum,hn,mul_one]
  refine ⟨c,?_⟩
  rw [mach,hs,show (boost c a).ρ = a.ρ from rfl,show (boost c a).p = a.p from rfl]
  have he : a.ρ*x^2/(g.γ*a.p) = M^2 := by
    rw [show x^2 = M^2*(g.γ*a.p/a.ρ) by
      rw [show x = M*Real.sqrt (g.γ*a.p/a.ρ) from rfl,mul_pow,Real.sq_sqrt (by positivity)]]
    field_simp
  rw [he,Real.sqrt_sq hm]

theorem all_mach (h : Oriented g ν D a b) {M : ℝ} (hm : 0 ≤ M) :
    ∃ c : A → ℝ, mach g (boost c a) = M ∧
      Oriented g ν (speed ν c D) (boost c a) (boost c b) ∧
      revBoth g ν (speed ν c D) (boost c a) (boost c b) = revBoth g ν D a b ∧
      shockBoth g ν (speed ν c D) (boost c a) (boost c b) = shockBoth g ν D a b := by
  obtain ⟨c,hc⟩ := prescribe g a (admissibility.mp h).2.1 hm
  obtain ⟨ho,_,_,hr,hs⟩ := boosted h c
  exact ⟨c,hc,ho,hr,hs⟩

/-- Two compressive faces can mask an expansion jump at the third
phase. The phases here have a common exponent but may differ in stiff
pressure and reference energy. A bound on the heat capacities ensures
that the mixture entropy flux still increases. -/
theorem total_insufficient (h : Admissible g ν D a b) (hp : a.p < b.p)
    (f : Fin 3 → EOS) (hg : ∀ i, (f i).γ = g.γ)
    (hc : (f 0).cv < (f 1).cv + (f 2).cv) :
    ∃ L R : Fin 3 → State A, (∀ i, RH (f i) ν D (L i) (R i)) ∧
      0 < (∑ i, (entropyFlux (f i) ν D (R i) - entropyFlux (f i) ν D (L i))) ∧
      ¬Oriented (f 0) ν D (L 0) (R 0) ∧
      Oriented (f 1) ν D (L 1) (R 1) ∧ Oriented (f 2) ν D (L 2) (R 2) := by
  have hn := h.2.1
  have hv (i : Fin 3) : RH (f i) ν D a b := by
    rw [equivalent,hg]
    exact equivalent.mp h.1
  have hj : 0 < j ν D a := by
    rcases h.2.2 with h1|h2
    · exact h1.2
    exact (hp.ne h2.1).elim
  have ho (i : Fin 3) : Oriented (f i) ν D a b :=
    Or.inl ⟨hv i,hn,Or.inl ⟨hp,hj⟩⟩
  let σ := j ν D a*Jump.entropy g.γ (b.p/a.p)
  have hs : 0 < σ := mul_pos hj (ShockEntropy.positive g.exponent
    ((one_lt_div a.pressure).mpr hp))
  have he (i : Fin 3) :
      entropyFlux (f i) ν D b - entropyFlux (f i) ν D a = (f i).cv*σ := by
    rw [(compress hn (hv i) hp hj).2.2.2.2.2.1,hg]
    unfold σ
    ring
  refine ⟨(fun i => if i=0 then b else a),(fun i => if i=0 then a else b),
    ?_,?_,?_,ho 1,ho 2⟩
  · intro i
    by_cases hi : i = 0
    · simp only [hi,if_true]
      have r := hv 0
      exact ⟨r.mass.symm,fun j => (r.momentum j).symm,r.energyFlux.symm⟩
    simp only [if_neg hi]
    exact hv i
  · simp only [Fin.sum_univ_three,if_true,show (1:Fin 3) ≠ 0 by decide,
      show (2:Fin 3) ≠ 0 by decide,if_false]
    linarith only [he 0, he 1, he 2, mul_lt_mul_of_pos_right hc hs]
  intro hr
  have hm := (admissibility.mp hr).2.2
  simp only [if_true] at hm
  linarith only [hm,he 0,mul_pos (f 0).capacity hs]

end Kasumi.FrontHeat
#print axioms Kasumi.FrontHeat.move
#print axioms Kasumi.FrontHeat.equivalent
#print axioms Kasumi.FrontHeat.identity
#print axioms Kasumi.FrontHeat.equal_pressure
#print axioms Kasumi.FrontHeat.null
#print axioms Kasumi.FrontHeat.compress
#print axioms Kasumi.FrontHeat.split
#print axioms Kasumi.FrontHeat.strict_iff
#print axioms Kasumi.FrontHeat.reverse_u
#print axioms Kasumi.FrontHeat.reverse_j
#print axioms Kasumi.FrontHeat.reverse_rh
#print axioms Kasumi.FrontHeat.reverse_entropy
#print axioms Kasumi.FrontHeat.entropy_nonneg
#print axioms Kasumi.FrontHeat.direction
#print axioms Kasumi.FrontHeat.admissibility
#print axioms Kasumi.FrontHeat.splitBoth
#print axioms Kasumi.FrontHeat.strictBoth
#print axioms Kasumi.FrontHeat.rest_shift
#print axioms Kasumi.FrontHeat.mass_shift
#print axioms Kasumi.FrontHeat.power_shift
#print axioms Kasumi.FrontHeat.boosted_rh
#print axioms Kasumi.FrontHeat.boosted
#print axioms Kasumi.FrontHeat.prescribe
#print axioms Kasumi.FrontHeat.all_mach
#print axioms Kasumi.FrontHeat.total_insufficient
