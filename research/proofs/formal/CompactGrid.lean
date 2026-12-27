import CompactWidth
import TransferJoint

/-! An exact rational subdivision. When every observation accepts the full range, the result is already a singleton at zero iterations. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}
variable {P : Fin m → Channel ℚ} {b l w d e : ℚ} {q₀ : ℝ}

def halve (ok : ℚ → Bool) (s : ℚ × ℚ) :=
  let mid := (s.1+s.2)/2
  if ok mid then (mid,s.2) else (s.1,mid)

def find (ok : ℚ → Bool) (full : ℚ) : ℕ → ℚ × ℚ
  | 0 => if ok full then (full,full) else (0,full)
  | k+1 =>
    let box := find ok full k
    if box.1=box.2 then box else halve ok box

structure Fits (full : ℚ) (x : ℝ) (k : ℕ) (s : ℚ × ℚ) : Prop where
  low : 0≤s.1
  near : (s.1:ℝ)≤x
  far : x≤(s.2:ℝ)
  high : s.2≤full
  size : s.2-s.1≤full/2^k

variable {ok : ℚ → Bool} {full : ℚ} {box : ℚ × ℚ}
def Oracle (full : ℚ) (x : ℝ) (ok : ℚ → Bool) :=
  ∀ y, 0≤y → y≤full → (ok y=true ↔ (y:ℝ)≤x)

theorem shrink_box (h : Fits full x k box) (h₀ : Oracle full x ok) :
    Fits full x (k+1) (halve ok box) := by
  have hu : box.1≤box.2 := by exact_mod_cast h.near.trans h.far
  have hi : box.1≤(box.1+box.2)/2 := by linarith only [hu]
  have hj : (box.1+box.2)/2≤box.2 := by linarith only [hu]
  have hh := h₀ _ (h.low.trans hi) (hj.trans h.high)
  rw [halve]
  split
  · refine ⟨h.low.trans hi,hh.mp ‹_›,h.far,h.high,?_⟩
    dsimp only;rw [pow_succ,div_mul_eq_div_div];linarith only [h.size]
  exact ⟨h.low,h.near,(not_le.mp (hh.not.mp ‹_›)).le,hj.trans h.high,by
    dsimp only;rw [pow_succ,div_mul_eq_div_div];linarith only [h.size]⟩

theorem fits (hx : x∈Set.Icc (0:ℝ) (full:ℝ)) (h₀ : Oracle full x ok) (k : ℕ) :
    Fits full x k (find ok full k) := by
  have hh : 0≤full := by exact_mod_cast hx.1.trans hx.2
  induction k with
  | zero =>
    rw [find]
    split
    · exact ⟨hh,(h₀ _ hh le_rfl).mp ‹_›,hx.2,le_rfl,by simp [hh]⟩
    exact ⟨le_rfl,by simpa using hx.1,hx.2,le_rfl,by simp⟩
  | succ k ih =>
    rw [find]
    split
    · exact ⟨ih.low,ih.near,ih.far,ih.high,by rw [‹(find ok full k).1=_›,sub_self];positivity⟩
    exact shrink_box ih h₀

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.shrink_box
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.fits
