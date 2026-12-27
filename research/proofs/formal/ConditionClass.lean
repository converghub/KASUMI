import ConditionPairOrder
import ConditionOuter

/-! Classify readings that permit a directed reduction before looking at their reported values. All powers through degree five are covered at every N ≥ 2. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open Buried.Moment Buried.Moment.Higher

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}

variable {p q : Pol} {n : ℕ}

def directional (o : Data) (f : Device) := f.degree<2*o.n ∨ o.n=2 ∨ exteriorClass o f

def marked (o : Data) (P : List Device) :=
  decide (∀ f∈P, f.degree<2*o.n ∨ o.n=2 ∨ f.origin≤o.lo ∨ o.hi≤f.origin ∨ Even (f.degree-o.n))

theorem marked_iff : marked o P=true ↔ ∀ f∈P, directional o f := by
  rw [marked,decide_eq_true_eq]
  rfl

theorem below_six (hn : 2≤o.n) (hk : ∀ f∈P, f.degree≤5) : marked o P=true := by
  apply marked_iff.mpr
  intro f hf
  have := hk f hf
  unfold directional
  by_cases he : o.n=2
  · exact .inr (.inl he)
  exact .inl (by omega)

def signAt (o : Data) (b : Band) (f : Device) :=
  if f.degree<2*o.n then uphill b.p else if o.n=2 then pairFlip o f else upside o f

def adjusted (o : Data) (table : Array Pol) (f : Device) :=
  let b := encode o.n table f
  reverseIf (signAt o b f) b

def corrected (o : Data) (P : List Device) :=
  adjusted o (bank o.n (newtonRow o) (peak P))

theorem corrected_exact (o : Data) (P : List Device) (f : Device) (x : ℝ) :
    Holds (corrected o P f) x ↔ Holds (encoded o P f) x := reverse_exact _ _ _

theorem directed_record (h : Basis o a) (hm : marked o P=true) :
    RightWay (matrices o) (P.map (corrected o P)) := by
  intro b hb x hx y hy hxy
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
  change E (reverseIf (signAt o (encoded o P f) f) (encoded o P f)).p y ≤
    E (reverseIf (signAt o (encoded o P f) f) (encoded o P f)).p x
  rw [reverse_eval,reverse_eval,signAt]
  by_cases hk : f.degree<2*o.n
  · rw [if_pos hk]
    exact tilt (linear_below_twice o hf hk) hxy
  obtain ⟨A,ha⟩ := (hold_at h x).mp hx
  obtain ⟨B,hb⟩ := (hold_at h y).mp hy
  rw [if_neg hk,observe ha hf,observe hb hf]
  by_cases hn : o.n=2
  · rw [if_pos hn]
    exact pair_order hn f ha hb hxy
  rw [if_neg hn]
  exact exterior_order h ((((marked_iff.mp hm) f hf).resolve_left hk).resolve_left hn) ha hb hxy

end Kasumi.Condition
#print axioms Kasumi.Condition.marked_iff
#print axioms Kasumi.Condition.below_six
#print axioms Kasumi.Condition.corrected_exact
#print axioms Kasumi.Condition.directed_record
