import PressureExactAdvance

/-! The recursive solver advances one state at a time. Its decreasing natural measure is a proof term and is not evaluated at runtime. -/
namespace Kasumi.PressureExact
open PressureWork

def Within (o : Reader) (q : ℚ) : Window → ℕ → Prop
  | w,0 => ∀ z, stage o q w ≠ .inr z
  | w,n+1 => ∀ z, stage o q w = .inr z → Within o q z n

def Eventual (o : Reader) (q : ℚ) (w : Window) := ∃ n, Within o q w n

variable {o : Reader} {q : ℚ} {w z : Window}

open Classical in
noncomputable def ticks (h : Eventual o q w) := Nat.find h

theorem remaining (h : Eventual o q w) (he : stage o q w=.inr z) :
    ∃ n, ticks h=n+1 ∧ Within o q z n := by
  classical
  have hn : Within o q w (ticks h) := Nat.find_spec h
  cases ht : ticks h with
  | zero =>
    rw [ht,Within] at hn
    exact (hn z he).elim
  | succ n =>
    rw [ht,Within] at hn
    exact ⟨n,rfl,hn z he⟩

theorem tail_eventual (h : Eventual o q w) (he : stage o q w=.inr z) : Eventual o q z := by
  obtain ⟨n,_,hn⟩ := remaining h he
  exact ⟨n,hn⟩

theorem decrease (h : Eventual o q w) (he : stage o q w=.inr z) :
    ticks (tail_eventual h he)<ticks h := by
  classical
  obtain ⟨n,ht,hn⟩ := remaining h he
  rw [ht]
  exact Nat.lt_succ_of_le (Nat.find_min' (tail_eventual h he) hn)

def search (o : Reader) (q : ℚ) (w : Window) (h : Eventual o q w) : Report :=
  match he : stage o q w with
  | .inl r => r
  | .inr z => search o q z (tail_eventual h he)
termination_by ticks h
decreasing_by exact decrease h he

theorem search_valid {F : ℝ → ℝ} {M x : ℝ} (hc : Calibrated F o M)
    (hx : x ∈ Domain) (hp : PeakAt F x) (hw : Contains x w) {n : ℕ}
    (hn : Within o q w n) (h : Eventual o q w) :
    let r := search o q w h
    Certificate F q r ∧ r.window.depth ≤ w.depth+n := by
  induction n generalizing w with
  | zero =>
    rw [search]
    split
    · rename_i he
      refine ⟨stage_sound hc hx hp hw he,?_⟩
      rcases (accept_stage _ _ _ _ he).1 with rfl|rfl <;> exact le_rfl
    rename_i z he
    exact (hn z he).elim
  | succ n ih =>
    rw [search]
    split
    · rename_i he
      refine ⟨stage_sound hc hx hp hw he,?_⟩
      rcases (accept_stage _ _ _ _ he).1 with rfl|rfl <;> exact Nat.le_add_right _ _
    rename_i z he
    obtain ⟨hz,hd⟩ := keep_peak hc hx hp hw he
    obtain ⟨ha,hb⟩ := ih hz (hn z he) (tail_eventual h he)
    exact ⟨ha,hb.trans (by omega)⟩

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.remaining
#print axioms Kasumi.PressureExact.tail_eventual
#print axioms Kasumi.PressureExact.decrease
#print axioms Kasumi.PressureExact.search_valid
