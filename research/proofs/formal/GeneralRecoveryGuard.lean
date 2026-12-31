import GeneralRecovery

/-! Sign-restricted recovery. The lower endpoints are clipped only
where a physical sign is requested, not on signed discretization errors. -/

noncomputable section
namespace Kasumi.General.Recovery
open scoped Classical
variable {X Y ι : Type*} [Fintype ι]

def clipped (pos : ι → Prop) (v r : ι → ℝ) (i : ι) : ℝ :=
  if pos i then max 0 (v i - r i) else v i - r i

/-- Only reports compatible with at least one state must respect the sign
mask. Exact balance is imposed even on impossible reports. -/
def Guarded (ok : X → Y → Prop) (target : X → ι → ℝ) (total : Y → ℝ)
    (pos : ι → Prop) (r : ι → ℝ) : Prop :=
  ∃ g : Y → ι → ℝ, (∀ y, ∑ i, g y i = total y) ∧
    ∀ x y, ok x y → ∀ i, |g y i - target x i| ≤ r i ∧ (pos i → 0 ≤ g y i)

omit [Fintype ι] in
theorem clip_iff (pos : ι → Prop) (v r : ι → ℝ) (i : ι) (g : ℝ) :
    (|g - v i| ≤ r i ∧ (pos i → 0 ≤ g)) ↔
    clipped pos v r i ≤ g ∧ g ≤ v i + r i := by
  rw [abs_le]
  have eq : (-r i ≤ g - v i ∧ g - v i ≤ r i) ↔ (v i - r i ≤ g ∧ g ≤ v i + r i) := by
    constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith only [h, k]
  rw [eq]
  by_cases hi : pos i
  · simp only [clipped, if_true, max_le_iff, hi, true_implies]
    exact ⟨fun h => ⟨⟨h.2, h.1.1⟩, h.1.2⟩, fun h => ⟨⟨h.1.2, h.2⟩, h.1.1⟩⟩
  simp [clipped,hi]

variable [Nonempty ι]

/-- Clipping changes only the lower sum test when true values already have
the selected signs. Radius nonnegativity follows on every occupied fibre. -/
theorem guarded_iff (ok : X → Y → Prop) (target : X → ι → ℝ) (total : Y → ℝ)
    (pos : ι → Prop) (r : ι → ℝ) (hs : ∀ x y, ok x y → ∀ i, pos i → 0 ≤ target x i) :
    Guarded ok target total pos r ↔
    (∀ x z y, ok x y → ok z y → ∀ i, |target x i - target z i| ≤ 2 * r i) ∧
      ∀ y (xs : ι → X), (∀ i, ok (xs i) y) →
        (∑ i, clipped pos (target (xs i)) r i) ≤ total y ∧
        total y ≤ ∑ i, (target (xs i) i + r i) := by
  unfold Guarded
  simp_rw [clip_iff]
  rw [intervals ok (fun x _ => clipped pos (target x) r)
    (fun x _ i => target x i + r i) total]
  refine and_congr_left' ?_
  constructor
  · intro h x z y hx hz i
    have lower (v : ι → ℝ) : v i - r i ≤ clipped pos v r i := by
      unfold clipped
      split
      · exact le_max_right _ _
      · exact le_rfl
    have h1 := (lower _).trans (h x z y hx hz i)
    have h2 := (lower _).trans (h z x y hz hx i)
    apply abs_le.mpr
    constructor <;> linarith only [h1,h2]
  intro h x z y hx hz i
  have h1 := (abs_le.mp (h x z y hx hz i)).2
  have h2 : target x i - r i ≤ target z i + r i := by linarith only [h1]
  unfold clipped
  split
  · rename_i hi
    have hn : 0 ≤ r i := by linarith only [h1, (abs_le.mp (h x z y hx hz i)).1]
    exact max_le (add_nonneg (hs z y hz i hi) hn) h2
  · exact h2

end Kasumi.General.Recovery
#print axioms Kasumi.General.Recovery.clip_iff
#print axioms Kasumi.General.Recovery.guarded_iff
