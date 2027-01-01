import sweep_heat

/-! Pair damping with unequal masses and a coefficient that may depend
on all previous heating. Each edge carries one of four oriented labels.
Only the classification of the loss changes when the label changes. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material.Sweep

inductive Channel
  | drag
  | fluid
  | solid
  | slip

def dissipate (c : Channel) (amount err : ℝ) : Ledger :=
  match c with
  | .drag => ⟨0,amount,0,0,0,0,0,err⟩
  | .fluid => ⟨0,0,amount,0,0,0,0,err⟩
  | .solid => ⟨0,0,0,amount,0,0,0,err⟩
  | .slip => ⟨0,0,0,0,amount,0,0,err⟩

theorem dissipation_nonnegative (c : Channel) (err : ℝ) {amount : ℝ} (h : 0 ≤ amount) :
    Nonnegative (dissipate c amount err) := by
  cases c <;> simp [dissipate,Nonnegative,h]

theorem dissipation_balance (c : Channel) {a b amount err : ℝ}
    (h : b-a+amount = err) : Balanced a b (dissipate c amount err) := by
  cases c <;> simpa [Balanced,dissipate] using h

def dampingFactor (m n h d : ℝ) := 1+h*d*(1/m+1/n)/2
def dampingRate (m n h d u v : ℝ) := (u-v)/dampingFactor m n h d
def mismatch (m n h d u v z : ℝ) := dampingFactor m n h d*z-(u-v)

variable {m n h d : ℝ}

theorem factor_bound (hm : 0 < m) (hn : 0 < n) (hh : 0 < h) (hd : 0 ≤ d) :
    1 ≤ dampingFactor m n h d :=
  le_add_of_nonneg_right (by positivity)

theorem midpoint_iff (hm : 0 < m) (hn : 0 < n) (hh : 0 < h) (hd : 0 ≤ d) (u v z : ℝ) :
    z = (u + (u-h*d*z/m) - (v + (v+h*d*z/n)))/2 ↔ z = dampingRate m n h d u v := by
  have hf := one_pos.trans_le (factor_bound hm hn hh hd)
  rw [dampingRate,eq_div_iff hf.ne',dampingFactor]
  constructor <;> intro he <;> field_simp at * <;> linarith only [he]

theorem zero_mismatch (hm : 0 < m) (hn : 0 < n) (hh : 0 < h) (hd : 0 ≤ d) (u v : ℝ) :
    mismatch m n h d u v (dampingRate m n h d u v) = 0 := by
  have hf := one_pos.trans_le (factor_bound hm hn hh hd)
  rw [mismatch,dampingRate,mul_div_cancel₀ _ hf.ne',sub_self]

theorem mismatch_bound (hm : 0 < m) (hn : 0 < n) (hh : 0 < h) (hd : 0 ≤ d) (u v z : ℝ) :
    |z-dampingRate m n h d u v| ≤ |mismatch m n h d u v z| := by
  have hf := factor_bound hm hn hh hd
  have he : mismatch m n h d u v z = dampingFactor m n h d * (z-dampingRate m n h d u v) := by
    unfold mismatch dampingRate
    rw [mul_sub,mul_div_cancel₀ _ (one_pos.trans_le hf).ne']
  rw [he,abs_mul,abs_of_pos (one_pos.trans_le hf)]
  exact le_mul_of_one_le_left (abs_nonneg _) hf

theorem damping_momentum (hm : 0 < m) (hn : 0 < n) (u v I : ℝ) :
    m*(u-I/m)+n*(v+I/n) = m*u+n*v := by
  rw [mul_sub,mul_add,mul_div_cancel₀ _ hm.ne',mul_div_cancel₀ _ hn.ne']
  ring

theorem trial_damping (hm : 0 < m) (hn : 0 < n) (u v h d z : ℝ) :
    kinetic m (u-h*d*z/m) + kinetic n (v+h*d*z/n)
      - (kinetic m u + kinetic n v) + h*d*z^2 = h*d*z*mismatch m n h d u v z := by
  unfold kinetic mismatch dampingFactor
  field_simp
  ring

theorem damping_heat (hm : 0 < m) (hn : 0 < n) (hh : 0 < h) (hd : 0 ≤ d) (u v : ℝ) :
    let z := dampingRate m n h d u v
    kinetic m (u-h*d*z/m) + kinetic n (v+h*d*z/n)
      - (kinetic m u + kinetic n v) = -(h*d*z^2) := by
  have he := trial_damping hm hn u v h d (dampingRate m n h d u v)
  rw [zero_mismatch hm hn hh hd,mul_zero] at he
  exact eq_neg_of_add_eq_zero_left he

/-- An edge compares two scalar velocities of the same component.
Its coefficient is frozen for this substep, using the accumulated book. -/
structure Edge (ι : Type*) where
  i : ι
  j : ι
  distinct : i ≠ j
  dt : ℝ
  step : 0 < dt
  law : Ledger → ℝ
  sign : ∀ q, Nonnegative q → 0 ≤ law q
  kind : Channel

structure Damped (ι : Type*) where
  velocity : ι → ℝ
  book : Ledger

variable {ι : Type*} [DecidableEq ι] (M : ι → ℝ)

def exchanged (e : Edge ι) (s : Damped ι) (z : ℝ) : Damped ι where
  velocity := fun i => if i = e.i then s.velocity i - e.dt * e.law s.book * z / M i
    else if i = e.j then s.velocity i + e.dt * e.law s.book * z / M i
    else s.velocity i
  book := combine s.book (dissipate e.kind (e.dt * e.law s.book * z^2) 0)

def exchange (e : Edge ι) (s : Damped ι) :=
  exchanged M e s
    (dampingRate (M e.i) (M e.j) e.dt (e.law s.book) (s.velocity e.i) (s.velocity e.j))

def Link (e : Edge ι) (s t : Damped ι) : Prop :=
  ∃ z : ℝ, z = (s.velocity e.i + t.velocity e.i - (s.velocity e.j + t.velocity e.j))/2 ∧
    t = exchanged M e s z

theorem link_iff (hm : ∀ i, 0 < M i) (e : Edge ι) {s t : Damped ι}
    (hs : Nonnegative s.book) : Link M e s t ↔ t = exchange M e s := by
  have he (z : ℝ) :
      z = (s.velocity e.i + (exchanged M e s z).velocity e.i -
        (s.velocity e.j + (exchanged M e s z).velocity e.j))/2 ↔
      z = dampingRate (M e.i) (M e.j) e.dt (e.law s.book) (s.velocity e.i) (s.velocity e.j) := by
    simp only [exchanged,if_true,if_neg e.distinct.symm]
    exact midpoint_iff (hm _) (hm _) e.step (e.sign _ hs) _ _ _
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [(he z).mp hz]
    rfl
  · rintro rfl
    exact ⟨_,(he _).mpr rfl,rfl⟩

theorem exchange_nonnegative (e : Edge ι) {s : Damped ι} (hs : Nonnegative s.book) :
    Nonnegative (exchange M e s).book :=
  combine_nonnegative hs (dissipation_nonnegative _ _ (mul_nonneg
    (mul_nonneg e.step.le (e.sign _ hs)) (sq_nonneg _)))

def DampingRun : List (Edge ι) → Damped ι → Damped ι → Prop
  | [], s, t => t = s
  | e::es, s, t => ∃ r, Link M e s r ∧ DampingRun es r t

theorem damping_run_unique (hm : ∀ i, 0 < M i) (es : List (Edge ι)) (s : Damped ι)
    (hs : Nonnegative s.book) : ∃! t, DampingRun M es s t := by
  induction es generalizing s with
  | nil => exact ⟨s,rfl,fun _ h => h⟩
  | cons e es ih =>
    obtain ⟨t,ht,hu⟩ := ih (exchange M e s) (exchange_nonnegative M e hs)
    refine ⟨t,⟨_,(link_iff M hm e hs).mpr rfl,ht⟩,?_⟩
    rintro t' ⟨r,hr,ht'⟩
    rw [(link_iff M hm e hs).mp hr] at ht'
    exact hu t' ht'

variable [Fintype ι]

def energySum (s : Damped ι) := ∑ i, kinetic (M i) (s.velocity i)
def momentumSum (s : Damped ι) := ∑ i, M i * s.velocity i

theorem exchange_sum (e : Edge ι) (s : Damped ι) (z : ℝ) (f : ι → ℝ → ℝ) :
    let u := (exchanged M e s z).velocity
    (∑ i, f i (u i)) - ∑ i, f i (s.velocity i) =
      f e.i (s.velocity e.i - e.dt*e.law s.book*z/M e.i) +
      f e.j (s.velocity e.j + e.dt*e.law s.book*z/M e.j) -
      (f e.i (s.velocity e.i) + f e.j (s.velocity e.j)) := by
  let I := e.dt*e.law s.book*z
  let a := f e.i (s.velocity e.i - I/M e.i) - f e.i (s.velocity e.i)
  let b := f e.j (s.velocity e.j + I/M e.j) - f e.j (s.velocity e.j)
  have hx (i : ι) : f i ((exchanged M e s z).velocity i) - f i (s.velocity i) =
      (if i = e.i then a else 0) + (if i = e.j then b else 0) := by
    by_cases h : i = e.i
    · subst i
      simp [exchanged,e.distinct,a,I]
    · by_cases hj : i = e.j
      · subst i
        simp [exchanged,h,b,I]
      · simp [exchanged,h,hj]
  dsimp only
  rw [← Finset.sum_sub_distrib]
  simp only [hx,Finset.sum_add_distrib]
  simp [a,b,I]
  ring

theorem exchange_momentum (hm : ∀ i, 0 < M i) (e : Edge ι) (s : Damped ι) :
    momentumSum M (exchange M e s) = momentumSum M s := by
  apply sub_eq_zero.mp
  unfold momentumSum exchange
  rw [exchange_sum M e s _ (fun i v => M i*v)]
  exact sub_eq_zero.mpr (damping_momentum (hm _) (hm _) _ _ _)

theorem exchange_balance (hm : ∀ i, 0 < M i) (e : Edge ι) {s : Damped ι}
    {a b : ℝ} (hs : Nonnegative s.book) (hb : Balanced a (b+energySum M s) s.book) :
    Balanced a (b+energySum M (exchange M e s)) (exchange M e s).book := by
  apply combine_balance hb
  apply dissipation_balance
  unfold energySum exchange
  rw [add_sub_add_left_eq_sub,exchange_sum M e s _ (fun i v => kinetic (M i) v)]
  rw [damping_heat (hm _) (hm _) e.step (e.sign _ hs),neg_add_cancel]

theorem damping_run_budget (hm : ∀ i, 0 < M i) {es : List (Edge ι)} {s t : Damped ι}
    {a b : ℝ} (hs : Nonnegative s.book) (hb : Balanced a (b+energySum M s) s.book)
    (hr : DampingRun M es s t) :
    Nonnegative t.book ∧ Balanced a (b+energySum M t) t.book ∧
      momentumSum M t = momentumSum M s ∧ t.book.defect = s.book.defect ∧
      t.book.input = s.book.input ∧ t.book.rev = s.book.rev ∧
      t.book.shock = s.book.shock := by
  induction es generalizing s with
  | nil =>
    change t = s at hr
    subst t
    exact ⟨hs,hb,rfl,rfl,rfl,rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨r,he,ht⟩ := hr
    rw [(link_iff M hm e hs).mp he] at ht
    obtain ⟨hn,hd,hv,hw,hi,hc,hq⟩ := ih (exchange_nonnegative M e hs)
      (exchange_balance M hm e hs hb) ht
    refine ⟨hn,hd,hv.trans (exchange_momentum M hm e s),?_⟩
    rw [hw,hi,hc,hq]
    cases hk : e.kind <;> simp [exchange,exchanged,combine,hk,dissipate]

end Kasumi.FreeBoundary.Material.Sweep
end
#print axioms Kasumi.FreeBoundary.Material.Sweep.dissipation_nonnegative
#print axioms Kasumi.FreeBoundary.Material.Sweep.dissipation_balance
#print axioms Kasumi.FreeBoundary.Material.Sweep.factor_bound
#print axioms Kasumi.FreeBoundary.Material.Sweep.midpoint_iff
#print axioms Kasumi.FreeBoundary.Material.Sweep.zero_mismatch
#print axioms Kasumi.FreeBoundary.Material.Sweep.mismatch_bound
#print axioms Kasumi.FreeBoundary.Material.Sweep.damping_momentum
#print axioms Kasumi.FreeBoundary.Material.Sweep.trial_damping
#print axioms Kasumi.FreeBoundary.Material.Sweep.damping_heat
#print axioms Kasumi.FreeBoundary.Material.Sweep.link_iff
#print axioms Kasumi.FreeBoundary.Material.Sweep.exchange_nonnegative
#print axioms Kasumi.FreeBoundary.Material.Sweep.damping_run_unique
#print axioms Kasumi.FreeBoundary.Material.Sweep.exchange_sum
#print axioms Kasumi.FreeBoundary.Material.Sweep.exchange_momentum
#print axioms Kasumi.FreeBoundary.Material.Sweep.exchange_balance
#print axioms Kasumi.FreeBoundary.Material.Sweep.damping_run_budget
