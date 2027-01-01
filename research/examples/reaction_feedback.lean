import reaction_power
import reaction_solve
import reaction_bracket

/-! The five irreversible channels heat cells. A partition of each row
allocates its production, and the temperatures of those same cells
determine the damping at the next step. The capacity of each cell is
one in these units. A separate evaluation argument allows for rounded
temperatures in a computed step. -/
noncomputable section
namespace Kasumi.Reaction
open Finset Grid

structure State (I C : Type) where
  x : I → ℝ
  v : I → ℝ
  temp : C → ℝ

structure Coupling (I R C : Type) [Fintype C] where
  g : Grid I R
  share : C → R → ℝ
  weights : ∀ c j, 0 ≤ share c j
  partition : ∀ j, ∑ c, share c j = 1
  gain : ℝ
  feedback : 0 ≤ gain

namespace Coupling
variable {I R C : Type} [Fintype I] [Fintype R] [Fintype C] (a : Coupling I R C)

def hot (θ : C → ℝ) : Grid I R :=
  { a.g with law := fun j =>
    { a.g.law j with
      d := (a.g.law j).d * (1 + a.gain * ∑ c, a.share c j * max (θ c) 0)
      passive := mul_nonneg (a.g.law j).passive (add_nonneg zero_le_one
        (mul_nonneg a.feedback (sum_nonneg fun c _ =>
          mul_nonneg (a.weights c j) (le_max_right _ _)))) } }

omit [Fintype I] [Fintype R] in
theorem damping_mono {θ φ : C → ℝ} (h : θ ≤ φ) (j : R) :
    ((a.hot θ).law j).d ≤ ((a.hot φ).law j).d :=
  mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
    (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (max_le_max (h c) le_rfl)
      (a.weights c j)) a.feedback) _) (a.g.law j).passive

def source (θ : C → ℝ) (w : I → ℝ) (c : C) :=
  ∑ j, a.share c j * (((a.hot θ).law j).shock (a.g.applyB w j) +
    ((a.hot θ).law j).visc (a.g.applyB w j))

theorem source_nonneg (θ : C → ℝ) (w : I → ℝ) (c : C) : 0 ≤ a.source θ w c :=
  sum_nonneg fun j _ => mul_nonneg (a.weights c j) (add_nonneg
    (((a.hot θ).law j).shock_nonneg _) (((a.hot θ).law j).visc_nonneg _))

theorem source_sum (θ : C → ℝ) (w : I → ℝ) :
    ∑ c, a.source θ w c = (a.hot θ).heating w := by
  rw [heating_rows,shockRate,← sum_add_distrib]
  unfold source
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul,a.partition,one_mul]
  rfl

theorem fixed_mechanics (θ : C → ℝ) (x v : I → ℝ) :
    (a.hot θ).mechanics x v = a.g.mechanics x v := rfl

omit [Fintype I] in
theorem fixed_cap (θ : C → ℝ) : (a.hot θ).cap = a.g.cap := rfl

def E (s : State I C) := a.g.mechanics s.x s.v + ∑ c, s.temp c

def stepWith (h : ℝ) (s : State I C) (θ : C → ℝ) (w : I → ℝ) : State I C where
  x := shift h s.x w
  v := reflect s.v w
  temp := s.temp + h • a.source θ w

def stepAt (h : ℝ) (s : State I C) (w : I → ℝ) := a.stepWith h s s.temp w

def Advance (h : ℝ) (s z : State I C) : Prop :=
  ∃ w, (a.hot s.temp).residual h s.x s.v w = 0 ∧ z = a.stepAt h s w

def Path (h : ℝ) (s : State I C) (p : ℕ → State I C) : Prop :=
  p 0 = s ∧ ∀ n, a.Advance h (p n) (p (n+1))

variable {h : ℝ} {s z : State I C} {p : ℕ → State I C}

theorem energy_step (h : ℝ) (s : State I C) (θ : C → ℝ) (w : I → ℝ) :
    a.E (a.stepWith h s θ w) - a.E s =
      (a.hot θ).mechanics (shift h s.x w) (reflect s.v w) -
      (a.hot θ).mechanics s.x s.v + h * (a.hot θ).heating w := by
  simp only [E,stepWith,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,
    ← mul_sum,source_sum,fixed_mechanics]
  ring

theorem energy_residual (h : ℝ) (s : State I C) (θ : C → ℝ) (w : I → ℝ) :
    a.E (a.stepWith h s θ w) - a.E s + h * (a.hot θ).reversibleRate w =
      h * (a.hot θ).inputRate w + ∑ i, (a.hot θ).residual h s.x s.v w i * w i := by
  rw [energy_step]
  linarith only [(a.hot θ).port_balance h s.x s.v w]

theorem energy_exact {w : I → ℝ} (hw : (a.hot s.temp).residual h s.x s.v w = 0) :
    a.E (a.stepAt h s w) - a.E s + h * (a.hot s.temp).reversibleRate w =
      h * (a.hot s.temp).inputRate w := by
  simp [stepAt,energy_residual,hw]

theorem energy_bound (hh : 0 < h) (ha : a.Advance h s z) :
    a.E z ≤ a.E s + h * a.g.cap := by
  obtain ⟨w,hw,rfl⟩ := ha
  apply sub_le_iff_le_add'.mp
  rw [stepAt,energy_step,← fixed_cap a s.temp]
  linarith only [(a.hot s.temp).step_bound hh.le hw]


def evolve (hh : 0 < h) (s : State I C) :=
  a.stepAt h s ((a.hot s.temp).midpoint hh s.x s.v)

theorem advance_iff (hh : 0 < h) (s z : State I C) :
    a.Advance h s z ↔ z = a.evolve hh s := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [((a.hot s.temp).midpoint_iff hh s.x s.v w).mp hw]
    rfl
  · rintro rfl
    exact ⟨_,(a.hot s.temp).midpoint_eq hh s.x s.v,rfl⟩

def orbit (hh : 0 < h) (s : State I C) : ℕ → State I C
  := Nat.rec s (fun _ z => a.evolve hh z)

theorem trajectory (hh : 0 < h) (s : State I C) :
    ∃! p, a.Path h s p := by
  refine ⟨a.orbit hh s,⟨rfl,fun n => (a.advance_iff hh _ _).mpr rfl⟩,?_⟩
  intro p hp
  funext n
  induction n with
  | zero => exact hp.1
  | succ n ih =>
    rw [(a.advance_iff hh _ _).mp (hp.2 n),ih]
    rfl

theorem growth (hh : 0 < h) (hp : a.Path h s p) (n : ℕ) :
    a.E (p n) ≤ a.E s + n * h * a.g.cap := by
  induction n with
  | zero => simp [hp.1]
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith only [a.energy_bound hh (hp.2 n),ih]

theorem warming (hh : 0 < h) (hp : a.Path h s p) (n : ℕ) (c : C) :
    s.temp c ≤ (p n).temp c := by
  induction n with
  | zero => rw [hp.1]
  | succ n ih =>
    obtain ⟨w,_,hz⟩ := hp.2 n
    rw [hz]
    exact ih.trans (le_add_of_nonneg_right (mul_nonneg hh.le (a.source_nonneg _ w c)))


/-- This defect is signed. Its second sum measures departure of the
recorded cell energies from the five-channel production update. -/
def defect (h : ℝ) (s z : State I C) (θ : C → ℝ) (w : I → ℝ) :=
  (∑ i, (a.hot θ).residual h s.x s.v w i * w i) +
    ∑ c, (z.temp c - (a.stepWith h s θ w).temp c)

theorem recorded_balance (θ : C → ℝ) (w : I → ℝ)
    (hx : z.x = shift h s.x w) (hv : z.v = reflect s.v w) :
    a.E z - a.E s = h * ((a.hot θ).work w + (a.hot θ).shockRate w) +
      a.defect h s z θ w := by
  have hd : a.E z - a.E (a.stepWith h s θ w) =
      ∑ c, (z.temp c - (a.stepWith h s θ w).temp c) := by
    simp only [E,hx,hv,stepWith,sum_sub_distrib,add_sub_add_left_eq_sub]
  unfold defect
  linarith only [hd,a.energy_step h s θ w,(a.hot θ).balance h s.x s.v w]

/-- Temperature sampling and the candidate midpoint may be arbitrary.
Only the position and velocity updates must be exact. -/
theorem computed_growth (hh : 0 < h) (p : ℕ → State I C) (θ : ℕ → C → ℝ)
    (w : ℕ → I → ℝ) (n : ℕ)
    (hx : ∀ m < n, (p (m+1)).x = shift h (p m).x (w m))
    (hv : ∀ m < n, (p (m+1)).v = reflect (p m).v (w m)) :
    a.E (p n) ≤ a.E (p 0) + n * h * a.g.cap +
      ∑ m ∈ range n, a.defect h (p m) (p (m+1)) (θ m) (w m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := Nat.lt_succ_self n
    have he := a.recorded_balance (θ n) (w n) (hx n hn) (hv n hn)
    have hb := (a.hot (θ n)).supply_bound (w n)
    rw [fixed_cap] at hb
    rw [Nat.cast_succ,sum_range_succ]
    linarith only [he,mul_le_mul_of_nonneg_left hb hh.le,
      ih (fun m hm => hx m (hm.trans hn)) (fun m hm => hv m (hm.trans hn))]

theorem local_bracket (hh : 0 < h) (s : State I C) (θ : C → ℝ) (w : I → ℝ) (j : R) :
    let k := a.hot θ
    (k.law j).Bracket (k.applyB (k.midpoint hh s.x s.v) j) (k.applyB w j)
      ((∑ i, |k.B j i|) * k.radius h s.x s.v w) := by
  let k := a.hot θ
  exact k.row_bracket (fun i => (abs_sub_comm _ _).le.trans (k.local_bound hh s.x s.v w i)) j

/-- Heating at one row changes the damping of another whenever they
both feed a cell that is already at nonnegative temperature. This
includes a pressure inlet heating a distinct dissipative row. -/
theorem shared_feedback (hh : 0 < h) (s : State I C) (w : I → ℝ) (j k : R) (c : C)
    (hg : 0 < a.gain) (hd : 0 < (a.g.law k).d) (ht : 0 ≤ s.temp c)
    (hj : 0 < a.share c j) (hk : 0 < a.share c k)
    (hq : 0 < ((a.hot s.temp).law j).shock (a.g.applyB w j) +
      ((a.hot s.temp).law j).visc (a.g.applyB w j)) :
    ((a.hot s.temp).law k).d < ((a.hot (a.stepAt h s w).temp).law k).d := by
  have hs : 0 < a.source s.temp w c := sum_pos'
    (fun r _ => mul_nonneg (a.weights c r)
      (add_nonneg (((a.hot s.temp).law r).shock_nonneg _)
        (((a.hot s.temp).law r).visc_nonneg _))) ⟨j,mem_univ _,mul_pos hj hq⟩
  have ha (b : C) : s.temp b ≤ (a.stepAt h s w).temp b :=
    le_add_of_nonneg_right (mul_nonneg hh.le (a.source_nonneg s.temp w b))
  have hc : s.temp c < (a.stepAt h s w).temp c :=
    lt_add_of_pos_right _ (mul_pos hh hs)
  refine mul_lt_mul_of_pos_left (add_lt_add_left
    (mul_lt_mul_of_pos_left (sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left
      (max_le_max (ha b) le_rfl) (a.weights b k)) ⟨c,mem_univ _,?_⟩) hg) _) hd
  rw [max_eq_left ht,max_eq_left (ht.trans (ha c))]
  exact mul_lt_mul_of_pos_left hc hk

/-- Compare two solves at identical position and velocity. If at the
cooler solution at least one active row would dissipate more under
the hotter law, the coupled midpoint cannot remain the same. -/
theorem changed_motion (hh : 0 < h) (x v : I → ℝ) {θ φ : C → ℝ} (ht : θ ≤ φ)
    (k : R) (hd : ((a.hot θ).law k).d < ((a.hot φ).law k).d)
    (hk : a.g.applyB ((a.hot θ).midpoint hh x v) k ≠ 0) :
    (a.hot θ).midpoint hh x v ≠ (a.hot φ).midpoint hh x v := by
  intro he
  let w := (a.hot θ).midpoint hh x v
  have hθ : (a.hot θ).residual h x v w = 0 := (a.hot θ).midpoint_eq hh x v
  have hφ : (a.hot φ).residual h x v w = 0 :=
    ((a.hot φ).midpoint_iff hh x v w).mpr he
  have hv : (∑ j, ((a.hot θ).law j).visc (a.g.applyB w j)) <
      ∑ j, ((a.hot φ).law j).visc (a.g.applyB w j) :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (a.damping_mono ht j) (sq_nonneg _))
      ⟨k,mem_univ _,mul_lt_mul_of_pos_right hd (sq_pos_of_ne_zero hk)⟩
  have hb (u : C → ℝ) (hz : (a.hot u).residual h x v w = 0) :
      a.g.mechanics (shift h x w) (reflect v w) - a.g.mechanics x v +
        h * (a.g.shockRate w + ∑ j, ((a.hot u).law j).visc (a.g.applyB w j)) =
        h * (a.g.work w + a.g.shockRate w) := by
    have hi := (a.hot u).balance h x v w
    simp only [hz,Pi.zero_apply,zero_mul,sum_const_zero,add_zero,heating_rows] at hi
    exact hi
  linarith only [hb θ hθ,hb φ hφ,mul_lt_mul_of_pos_left hv hh]

end Coupling
end Kasumi.Reaction
end

#print axioms Kasumi.Reaction.Coupling.damping_mono
#print axioms Kasumi.Reaction.Coupling.source_nonneg
#print axioms Kasumi.Reaction.Coupling.source_sum
#print axioms Kasumi.Reaction.Coupling.fixed_mechanics
#print axioms Kasumi.Reaction.Coupling.fixed_cap
#print axioms Kasumi.Reaction.Coupling.energy_step
#print axioms Kasumi.Reaction.Coupling.energy_residual
#print axioms Kasumi.Reaction.Coupling.energy_exact
#print axioms Kasumi.Reaction.Coupling.energy_bound
#print axioms Kasumi.Reaction.Coupling.advance_iff
#print axioms Kasumi.Reaction.Coupling.trajectory
#print axioms Kasumi.Reaction.Coupling.growth
#print axioms Kasumi.Reaction.Coupling.warming
#print axioms Kasumi.Reaction.Coupling.recorded_balance
#print axioms Kasumi.Reaction.Coupling.computed_growth
#print axioms Kasumi.Reaction.Coupling.local_bracket
#print axioms Kasumi.Reaction.Coupling.shared_feedback
#print axioms Kasumi.Reaction.Coupling.changed_motion
