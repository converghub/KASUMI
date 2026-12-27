import PhaseDrag
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
Simultaneous local relaxation. Each phase has a constant mass m and
heat capacity C, with fixed volume and no mass transfer. The laws k and h
are evaluated at one instant and can vary with time in the interval theorems.
Drag deposits half of each pair's kinetic loss on each of its two endpoints.
-/
noncomputable section
namespace Kasumi.PhaseODE
open PhaseDrag PhaseAffine Finset Set Real

variable {I A : Type*} [Fintype I] [Fintype A]

def momentum (m : I → ℝ) (v : I → A → ℝ) (a : A) := ∑ i, m i * v i a
def kinetic (m : I → ℝ) (v : I → A → ℝ) :=
  ∑ i, ∑ a, m i * (v i a)^2 / 2
def internal (C T : I → ℝ) := ∑ i, C i * T i
def energy (m C : I → ℝ) (v : I → A → ℝ) (T : I → ℝ) :=
  kinetic m v + internal C T
def entropy (C T : I → ℝ) := ∑ i, C i * log (T i)
def friction (v : I → A → ℝ) (T : I → ℝ) (k : I → I → ℝ) :=
  rate v (fun i => 1/T i) k
def conduction (h : I → I → ℝ) (T : I → ℝ) :=
  ∑ i, ∑ j, h i j * (T i-T j)^2 / (2*T i*T j)

structure At (m C : I → ℝ) (v : ℝ → I → A → ℝ) (T : ℝ → I → ℝ)
    (k h : I → I → ℝ) (t : ℝ) : Prop where
  mass : ∀ i, 0 < m i
  capacity : ∀ i, 0 < C i
  positive : ∀ i, 0 < T t i
  drag : Law k
  exchange : Law h
  accel : ∀ i a, HasDerivAt (fun s => v s i a) (-force (v t) k i a / m i) t
  warming : ∀ i, HasDerivAt (fun s => T s i)
    ((heat (v t) k i - lap h (T t) i)/C i) t

variable {m C : I → ℝ} {v : ℝ → I → A → ℝ} {T : ℝ → I → ℝ}
  {k h : I → I → ℝ} {t : ℝ}

theorem conduction_eq {θ : I → ℝ} (hθ : ∀ i, 0 < θ i) (hh : Symm h) :
    conduction h θ = ∑ i, -lap h θ i / θ i := by
  let f (i j : I) := - (h i j * (θ i-θ j)) / θ i
  have hp : (∑ i, -lap h θ i / θ i) = ∑ i, ∑ j, f i j := by
    simp only [lap,div_eq_mul_inv,←sum_neg_distrib,sum_mul,f]
  have he (i j : I) :
      h i j * (θ i-θ j)^2 / (2*θ i*θ j) = (f i j + f j i) / 2 := by
    have hi := hθ i
    have hj := hθ j
    unfold f
    rw [hh j i]
    field_simp
    ring
  have hc : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  rw [hp]
  unfold conduction
  simp only [he,div_eq_mul_inv,←sum_mul,sum_add_distrib,hc]
  ring

theorem rates (u : At m C v T k h t) :
    0 ≤ friction (v t) (T t) k ∧ 0 ≤ conduction h (T t) :=
  ⟨rate_nonneg _ _ (fun i => div_nonneg zero_le_one (u.positive i).le) u.drag,
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      div_nonneg (mul_nonneg (u.exchange.2 i j) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (u.positive i).le) (u.positive j).le)⟩

theorem momentum_deriv (u : At m C v T k h t) (a : A) :
    HasDerivAt (fun s => momentum m (v s) a) 0 t := by
  have hd (i : I) : HasDerivAt (fun s => m i * v s i a) (-force (v t) k i a) t := by
    simpa only [mul_div_cancel₀ _ (u.mass i).ne'] using (u.accel i a).const_mul (m i)
  have hsum := HasDerivAt.sum (u:=univ) (fun i _ => hd i)
  simpa only [momentum,force,sum_neg_distrib,balanced_force u.drag.1,neg_zero] using hsum

theorem kinetic_deriv (u : At m C v T k h t) :
    HasDerivAt (fun s => kinetic m (v s)) (-(∑ i, heat (v t) k i)) t := by
  have hd (i : I) (a : A) :
      HasDerivAt (fun s => m i * (v s i a)^2/2) (-(v t i a * force (v t) k i a)) t := by
    have hm := u.mass i
    convert (((u.accel i a).pow 2).const_mul (m i)).div_const 2 using 1
    norm_num
    field_simp
    ring
  have hsum := HasDerivAt.sum (u:=univ) (fun i _ =>
    HasDerivAt.sum (u:=univ) (fun a _ => hd i a))
  simpa only [kinetic,work _ u.drag.1,dot,sum_neg_distrib] using hsum

theorem internal_deriv (u : At m C v T k h t) :
    HasDerivAt (fun s => internal C (T s)) (∑ i, heat (v t) k i) t := by
  have hd (i : I) :
      HasDerivAt (fun s => C i * T s i) (heat (v t) k i - lap h (T t) i) t := by
    simpa only [mul_div_cancel₀ _ (u.capacity i).ne'] using (u.warming i).const_mul (C i)
  have hsum := HasDerivAt.sum (u:=univ) (fun i _ => hd i)
  simpa only [internal,sum_sub_distrib,balanced_force u.exchange.1,sub_zero] using hsum

theorem energy_deriv (u : At m C v T k h t) :
    HasDerivAt (fun s => energy m C (v s) (T s)) 0 t := by
  simpa only [energy,neg_add_cancel] using (kinetic_deriv u).add (internal_deriv u)

theorem entropy_deriv (u : At m C v T k h t) :
    HasDerivAt (fun s => entropy C (T s))
      (friction (v t) (T t) k + conduction h (T t)) t := by
  have hd (i : I) : HasDerivAt (fun s => C i * log (T s i))
      (1/T t i * heat (v t) k i + -lap h (T t) i/T t i) t := by
    have hc := u.capacity i
    have ht := u.positive i
    convert ((u.warming i).log ht.ne').const_mul (C i) using 1
    dsimp only
    field_simp
    ring
  rw [conduction_eq u.positive u.exchange.1]
  have hsum := HasDerivAt.sum (u:=univ) (fun i _ => hd i)
  simpa only [entropy,friction,rate,dot,sum_add_distrib] using hsum

theorem friction_zero (u : At m C v T k h t) :
    friction (v t) (T t) k = 0 ↔
      ∀ i j, 0 < k i j → v t i = v t j := by
  unfold friction rate dot
  rw [sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (div_nonneg zero_le_one (u.positive i).le) (nonnegative _ u.drag i))]
  constructor
  · intro he i j hij
    have hz := (mul_eq_zero.mp (he i (mem_univ i))).resolve_left
      (div_pos zero_lt_one (u.positive i)).ne'
    have hq : (∑ r, k i r * dist2 (v t) i r) = 0 :=
      (div_eq_zero_iff.mp hz).resolve_right (by norm_num)
    have hh := (sum_eq_zero_iff_of_nonneg (fun r _ =>
      mul_nonneg (u.drag.2 i r) (sum_nonneg fun _ _ => sq_nonneg _))).mp hq j (mem_univ j)
    have hv : dist2 (v t) i j = 0 := (mul_eq_zero.mp hh).resolve_left hij.ne'
    funext a
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hv a (mem_univ a)))
  intro he i _
  have hz : heat (v t) k i = 0 := by
    unfold heat
    rw [sum_eq_zero,zero_div]
    intro j _
    rcases (u.drag.2 i j).eq_or_lt with hj|hj
    · rw [←hj,zero_mul]
    simp [dist2,he i j hj]
  rw [hz,mul_zero]

theorem conduction_zero (u : At m C v T k h t) :
    conduction h (T t) = 0 ↔
      ∀ i j, 0 < h i j → T t i = T t j := by
  have hn (i j : I) : 0 ≤ h i j * (T t i-T t j)^2 / (2*T t i*T t j) :=
    div_nonneg (mul_nonneg (u.exchange.2 i j) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (u.positive i).le) (u.positive j).le)
  constructor
  · intro he i j hij
    have hz := (sum_eq_zero_iff_of_nonneg (fun r _ =>
      sum_nonneg (fun s _ => hn r s))).mp he i (mem_univ i)
    have hh := (sum_eq_zero_iff_of_nonneg (fun s _ => hn i s)).mp hz j (mem_univ j)
    have hd := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (u.positive i)) (u.positive j)
    have hq := (div_eq_zero_iff.mp hh).resolve_right hd.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hq).resolve_left hij.ne'))
  intro he
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  rcases (u.exchange.2 i j).eq_or_lt with hj|hj
  · rw [←hj,zero_mul,zero_div]
  simp [he i j hj]

/-- The active drag graph and heat graph may have different components. -/
theorem stationary (u : At m C v T k h t) :
    deriv (fun s => entropy C (T s)) t = 0 ↔
      (∀ i j, 0 < k i j → v t i = v t j) ∧ (∀ i j, 0 < h i j → T t i = T t j) := by
  rw [(entropy_deriv u).deriv,←friction_zero u,←conduction_zero u]
  exact add_eq_zero_iff_of_nonneg (rates u).1 (rates u).2

variable {a b : ℝ} {K H : ℝ → I → I → ℝ}

theorem constant_ends {f : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ s ∈ Icc a b, HasDerivAt f 0 s) : f b = f a := by
  rcases hab.eq_or_lt with he|hlt
  · rw [he]
  obtain ⟨_,_,hz⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz.symm).resolve_right (sub_pos.mpr hlt).ne')

theorem ordered {f r : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ s ∈ Icc a b, HasDerivAt f (r s) s)
    (hr : ∀ s ∈ Icc a b, 0 ≤ r s) : f a ≤ f b := by
  rcases hab.eq_or_lt with he|hlt
  · rw [he]
  obtain ⟨s,hs,hz⟩ := exists_hasDerivAt_eq_slope f r hlt
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  have hp := hr s (Ioo_subset_Icc_self hs)
  rw [hz,le_div_iff₀ (sub_pos.mpr hlt),zero_mul] at hp
  exact sub_nonneg.mp hp

theorem interval (hab : a ≤ b) (flow : ∀ s ∈ Icc a b, At m C v T (K s) (H s) s) :
    (∀ d, momentum m (v b) d = momentum m (v a) d) ∧
    energy m C (v b) (T b) = energy m C (v a) (T a) ∧
    kinetic m (v b) ≤ kinetic m (v a) ∧ internal C (T a) ≤ internal C (T b) ∧
    entropy C (T a) ≤ entropy C (T b) := by
  have he := constant_ends (f:=fun s => energy m C (v s) (T s)) hab
    (fun s hs => energy_deriv (flow s hs))
  have hi := ordered (f:=fun s => internal C (T s))
    (r:=fun s => ∑ i, heat (v s) (K s) i) hab (fun s hs => internal_deriv (flow s hs))
    (fun s hs => sum_nonneg fun i _ => nonnegative _ (flow s hs).drag i)
  refine ⟨fun d => constant_ends (f:=fun s => momentum m (v s) d) hab
    (fun s hs => momentum_deriv (flow s hs) d),he,?_,hi,?_⟩
  · change kinetic m (v b) + internal C (T b) = kinetic m (v a) + internal C (T a) at he
    change internal C (T a) ≤ internal C (T b) at hi
    linarith only [hi,he]
  exact ordered (f:=fun s => entropy C (T s))
    (r:=fun s => friction (v s) (T s) (K s) + conduction (H s) (T s)) hab
    (fun s hs => entropy_deriv (flow s hs))
    (fun s hs => add_nonneg (rates (flow s hs)).1 (rates (flow s hs)).2)

/-- A finite interval budget requiring primitive functions for the
two rates. The measured entropy change is computed independently. -/
theorem separate (hab : a ≤ b) (flow : ∀ s ∈ Icc a b, At m C v T (K s) (H s) s)
    {D X : ℝ → ℝ}
    (hd : ∀ s ∈ Icc a b, HasDerivAt D (friction (v s) (T s) (K s)) s)
    (hx : ∀ s ∈ Icc a b, HasDerivAt X (conduction (H s) (T s)) s)
    (measured : ℝ) :
    D a ≤ D b ∧ X a ≤ X b ∧
    entropy C (T b) - entropy C (T a) = (D b-D a) + (X b-X a) ∧
    measured - (D b-D a) - (X b-X a) =
      measured - (entropy C (T b) - entropy C (T a)) := by
  have hz (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun r => entropy C (T r) - (D r+X r)) 0 s := by
    simpa only [sub_self] using (entropy_deriv (flow s hs)).sub ((hd s hs).add (hx s hs))
  have he := constant_ends hab hz
  refine ⟨ordered hab hd (fun s hs => (rates (flow s hs)).1),
    ordered hab hx (fun s hs => (rates (flow s hs)).2),?_,?_⟩ <;> linarith only [he]

end Kasumi.PhaseODE
#print axioms Kasumi.PhaseODE.conduction_eq
#print axioms Kasumi.PhaseODE.rates
#print axioms Kasumi.PhaseODE.momentum_deriv
#print axioms Kasumi.PhaseODE.kinetic_deriv
#print axioms Kasumi.PhaseODE.internal_deriv
#print axioms Kasumi.PhaseODE.energy_deriv
#print axioms Kasumi.PhaseODE.entropy_deriv
#print axioms Kasumi.PhaseODE.friction_zero
#print axioms Kasumi.PhaseODE.conduction_zero
#print axioms Kasumi.PhaseODE.stationary
#print axioms Kasumi.PhaseODE.constant_ends
#print axioms Kasumi.PhaseODE.ordered
#print axioms Kasumi.PhaseODE.interval
#print axioms Kasumi.PhaseODE.separate
