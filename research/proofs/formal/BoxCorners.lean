import BoxLevel

/-! The pressure sum is a continuous piecewise linear function, with a positive and a negative unit jump in slope per interval. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

abbrev Jumps (K : Type) := List (K × K)
def events : List (Span K) → Jumps K
  | [] => []
  | I::P => (I.lo,1)::(I.hi,-1)::events P
def first : List (Span K) → K
  | [] => 2
  | I::P => min I.lo (first P)
def last : List (Span K) → K
  | [] => 2
  | I::P => max I.hi (last P)
def hinge (x : K) (e : K × K) := e.2 * max (x-e.1) 0
def after (T : Jumps K) (x : K) := (T.map (hinge x)).sum
def ascending (U V : K × K) := decide (U.1≤V.1)
def sortedEvents (P : List (Span K)) := (events P).mergeSort ascending

theorem start (hp : Sound P) : 1<first P := by
  induction P with
  | nil => norm_num [first]
  | cons I P ih => exact lt_min (sound_cons.mp hp).1 (ih (sound_cons.mp hp).2)

theorem lower (hi : I∈P) : first P≤I.lo := by
  induction P with
  | nil => contradiction
  | cons J P ih =>
    rcases List.mem_cons.mp hi with rfl|hh
    · exact min_le_left _ _
    exact (min_le_right _ _).trans (ih hh)

theorem upper (hi : I∈P) : I.hi≤last P := by
  induction P with
  | nil => contradiction
  | cons J P ih =>
    rcases List.mem_cons.mp hi with rfl|hh
    · exact le_max_left _ _
    exact (ih hh).trans (le_max_right _ _)

theorem ends (hp : Regular P) : depth P (first P)=base P ∧ depth P (last P)=top P := by
  have hl : rowAt P (first P)=P.map Span.lo := by
    apply List.map_congr_left
    exact fun _ he => max_eq_left ((min_le_left _ _).trans (lower he))
  have hu : rowAt P (last P)=P.map Span.hi := by
    apply List.map_congr_left
    intro I hi
    rw [pin,min_eq_right (upper hi),max_eq_right (hp _ hi)]
  rw [depth,depth,hl,hu];exact ⟨rfl,rfl⟩

theorem pin_eq (hi : I.lo≤I.hi) (x : ℝ) :
    pin x I=I.lo+max (x-I.lo) 0-max (x-I.hi) 0 := by
  unfold pin
  rcases le_total x I.lo with h|h
  · rw [min_eq_left (h.trans hi),max_eq_left h,max_eq_right (sub_nonpos.mpr h),
      max_eq_right (sub_nonpos.mpr (h.trans hi))];ring
  rcases le_total x I.hi with ht|ht
  · rw [min_eq_left ht,max_eq_right h,max_eq_left (sub_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr ht)];ring
  rw [min_eq_right ht,max_eq_right hi,max_eq_left (sub_nonneg.mpr h),
    max_eq_left (sub_nonneg.mpr ht)];ring

theorem expanded (hp : Regular P) (x : ℝ) : depth P x=base P+after (events P) x := by
  induction P with
  | nil => simp [depth,rowAt,base,after,events]
  | cons I P ih =>
    have h := ih (strip.mp hp).2
    simp only [events,depth,rowAt,List.map_cons,List.sum_cons,after,hinge,lower_cons,
      pin_eq (strip.mp hp).1] at h ⊢
    linarith only [h]

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.start
#print axioms Kasumi.PressureBox.lower
#print axioms Kasumi.PressureBox.upper
#print axioms Kasumi.PressureBox.ends
#print axioms Kasumi.PressureBox.pin_eq
#print axioms Kasumi.PressureBox.expanded
