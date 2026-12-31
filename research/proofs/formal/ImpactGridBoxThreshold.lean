import ImpactGridBoxRead

/-!
Strict separation gives a sign. Equality is returned only for an exact
point. An inconclusive interval is safe to refine, and at every rational
threshold every sufficiently high precision returns a conclusive result.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def inspect (a : Box) (q : ℚ) : Option Ordering :=
  if a.hi < q then some .lt else if q < a.lo then some .gt
  else if a.lo = q ∧ a.hi = q then some .eq else none

def Compares (x : ℝ) (q : ℚ) : Ordering → Prop
  | .lt => x < q
  | .eq => x = q
  | .gt => q < x

variable {x : ℝ} {q ε : ℚ} {a : Box}

theorem inspect_correct {v : Ordering} (h : Holds a x) (he : inspect a q = some v) :
    Compares x q v := by
  rw [inspect] at he
  split_ifs at he with hl hr hf
  · cases he
    exact lt_of_le_of_lt h.2 (Rat.cast_lt.mpr hl)
  · cases he
    exact lt_of_lt_of_le (Rat.cast_lt.mpr hr) h.1
  · cases he
    exact le_antisymm (hf.2 ▸ h.2) (hf.1 ▸ h.1)

theorem point_comparison (z q : ℚ) : (inspect (point z) q).isSome = true := by
  rcases lt_trichotomy z q with h|rfl|h
  · simp [inspect,point,h]
  · simp [inspect,point]
  simp [inspect,point,h,not_lt_of_ge h.le]

theorem inspect_far (h : Holds a x) (hw : width a ≤ ε) (hx : (ε:ℝ) < |x-(q:ℝ)|) :
    (inspect a q).isSome = true := by
  unfold inspect
  split
  · rfl
  split
  · rfl
  rename_i hl hr
  have h₁ : (q:ℝ) ≤ a.hi := Rat.cast_le.mpr (le_of_not_gt hl)
  have h₂ : (a.lo:ℝ) ≤ q := Rat.cast_le.mpr (le_of_not_gt hr)
  have h₃ : (a.hi:ℝ)-a.lo ≤ ε := by
    rw [←Rat.cast_sub]
    exact Rat.cast_le.mpr hw
  exfalso
  apply not_le_of_gt hx
  exact abs_le.mpr ⟨by linarith only [h₁,h₃,h.1],by linarith only [h₂,h₃,h.2]⟩

theorem eventually_decides (r : Request) (o : Reading) (q : ℚ) :
    ∃ p, ∀ m ≥ p, (inspect (enclosure r o m) q).isSome = true := by
  rcases reading_cases r o with ht|⟨v,hv⟩
  · obtain ⟨δ,hd,hs⟩ := exists_rat_btwn
      (abs_pos.mpr (sub_ne_zero.mpr (ht.irrational.ne_rat q)))
    exact ⟨requiredBits δ r.T r.U r.grid, fun m hm =>
      inspect_far (reading_holds r o m) (reading_width r o (Rat.cast_pos.mp hd) hm) hs⟩
  refine ⟨0,fun m _ => ?_⟩
  rw [hv]
  exact point_comparison v q

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.inspect_correct
#print axioms Kasumi.Impact.Port.GridBox.point_comparison
#print axioms Kasumi.Impact.Port.GridBox.inspect_far
#print axioms Kasumi.Impact.Port.GridBox.eventually_decides
