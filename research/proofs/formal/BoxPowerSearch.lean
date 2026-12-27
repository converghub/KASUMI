import BoxPowerExact

/-! A logarithmic number of power-sum queries brackets the first acceptable order. The upper neighbor already has a factor twelve to spare. -/
noncomputable section
namespace Kasumi.PressureBox
open Set


def locate (f : ℕ → ℚ) (target : ℚ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | k+1, lo, hi =>
    if lo=hi then hi else
    let j := (lo+hi)/2
    if f j≤target then locate f target k lo j
    else locate f target k (j+1) hi

theorem locate_ok (f : ℕ → ℚ) (target : ℚ) (hf : Antitone f)
    (k lo hi : ℕ) (h : lo≤hi) (ht : f hi≤target) (hl : ∀ j, j<lo → target<f j)
    (hw : hi-lo<2^k) :
    let n := locate f target k lo hi
    lo≤n ∧ n≤hi ∧ f n≤target ∧ ∀ j, j<n → target<f j := by
  induction k generalizing lo hi with
  | zero =>
    have he : lo=hi := by simp only [pow_zero] at hw; omega
    subst lo
    exact ⟨le_rfl,le_rfl,ht,hl⟩
  | succ k ih =>
    simp only [locate]
    split
    · next he => subst lo; exact ⟨le_rfl,le_rfl,ht,hl⟩
    rw [pow_succ] at hw
    split
    · next hb =>
        obtain ⟨a,b,c,d⟩ := ih lo ((lo+hi)/2) (by omega) hb hl (by omega)
        exact ⟨a,b.trans (by omega),c,d⟩
    next hb =>
      have hq : ∀ j, j<(lo+hi)/2+1 → target<f j :=
        fun j hj => lt_of_lt_of_le (lt_of_not_ge hb) (hf (by omega))
      obtain ⟨a,b,c,d⟩ := ih ((lo+hi)/2+1) hi (by omega) ht hq (by omega)
      exact ⟨le_trans (by omega) a,b,c,d⟩

def search (f : ℕ → ℚ) (target : ℚ) (cap : ℕ) :=
  locate f target (Nat.log 2 cap+1) 0 cap

theorem search_ok (f : ℕ → ℚ) (target : ℚ) (hf : Antitone f)
    (cap : ℕ) (hc : f cap≤target) :
    let n := search f target cap
    n≤cap ∧ f n≤target ∧ ∀ j, j<n → target<f j :=
  (locate_ok f target hf _ 0 cap (Nat.zero_le _) hc (fun _ h => (Nat.not_lt_zero _ h).elim)
    (by rw [Nat.sub_zero]; exact Nat.lt_pow_succ_log_self (by decide) _)).2

def floorAt (q : BuriedFV.QInput) (n : ℕ) : ℚ := 6/7*powerBudget q n

open BuriedFV
variable (q : QInput) (hv : validInput q=true) (y : ℚ)
def candidate (q : QInput) (y : ℚ) := search (floorAt q) y (qDepth q (2*y))

include hv
theorem floor_antitone : Antitone (floorAt q) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold floorAt
  linarith only [(envelope_bounds q hv n).2.2.2, (envelope_bounds q hv (n+1)).1]

theorem two_orders (hy : 0<y) :
    let n := candidate q y
    n≤qDepth q (2*y) ∧ floorAt q n≤y ∧ (∀ j, j<n → y<costAt q j) ∧
      12*costAt q (n+1)≤y := by
  have hh := (envelope_bounds q hv (qDepth q (2*y))).2.1.trans (cost_enough q hv hy)
  obtain ⟨a,b,c⟩ := search_ok (floorAt q) y (floor_antitone q hv) (qDepth q (2*y)) hh
  let n := candidate q y
  change (6:ℚ)/7*powerBudget q n ≤ y at b
  refine ⟨a,b,fun j hj => (c j hj).trans_le (envelope_bounds q hv j).2.1,?_⟩
  change 12*costAt q (n+1)≤y
  linarith only [b,(envelope_bounds q hv n).2.2.2,(envelope_bounds q hv (n+1)).2.2.1]

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.locate_ok
#print axioms Kasumi.PressureBox.search_ok
#print axioms Kasumi.PressureBox.floor_antitone
#print axioms Kasumi.PressureBox.two_orders
