import BoxRank
import BoxPacking

/-! Separable convex responses with a nondecreasing supporting slope. A gentle response is also monotone and 1-Lipschitz. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

def Sound (P : List (Span ℝ)) := ∀ I∈P, 1<I.lo
def Above (X : List ℝ) := ∀ x∈X, 1<x
def total {A : Type} [AddMonoid A] (F : A → A) (X : List A) := (X.map F).sum
def complement {A : Type} [Ring A] (q : A) (F : A → A) (x : A) := q*x-F x

structure ConvexResponse (F G : ℝ → ℝ) : Prop where
  increasing : ∀ x, 1<x → ∀ y, x≤y → G x≤G y
  support : ∀ x, 1<x → ∀ y, 1<y → G x*(y-x)≤F y-F x

def Gentle (F : ℝ → ℝ) := ∀ x, 1<x → ∀ y, x≤y → F x≤F y ∧ F y-F x≤y-x

theorem sound_cons : Sound (I::P) ↔ 1<I.lo ∧ Sound P := by simp [Sound]
theorem above_cons : Above (x::X) ↔ 1<x ∧ Above X := by simp [Above]

theorem domain_above (hp : Sound P) (h : FitsRow P X) : Above X := by
  unfold FitsRow at h
  induction h with
  | nil => simp [Above]
  | cons h _ ih =>
    obtain ⟨h₁,h₂⟩ := sound_cons.mp hp
    exact above_cons.mpr ⟨h₁.trans_le h.1,ih h₂⟩

theorem total_cons {A : Type} [AddMonoid A] (F : A → A) (x : A) (X : List A) :
    total F (x::X)=F x+total F X := List.sum_cons

theorem closes (q : ℝ) (F : ℝ → ℝ) (X : List ℝ) :
    total (complement q F) X=q*X.sum-total F X := by
  induction X with
  | nil => simp [total]
  | cons x X ih =>
    rw [total_cons,ih,List.sum_cons,total_cons,complement];ring

theorem tilted (h : ConvexResponse F G) (q : ℝ) :
    ConvexResponse (fun x => F x-q*x) (fun x => G x-q) := by
  refine ⟨fun x hx y hy => sub_le_sub_right (h.increasing x hx y hy) q,?_⟩
  intro x hx y hy
  linarith only [h.support x hx y hy]

theorem ordered_sum (h : Gentle F) (hx : Above X) (hh : List.Forall₂ (·≤·) X Y) :
    total F X≤total F Y ∧ total F Y-total F X≤Y.sum-X.sum := by
  induction hh with
  | nil => simp [total]
  | @cons x y X Y hxy _ ih =>
    obtain ⟨ha,hb⟩ := h x (above_cons.mp hx).1 y hxy
    obtain ⟨hc,hd⟩ := ih (above_cons.mp hx).2
    rw [total_cons,total_cons,List.sum_cons,List.sum_cons]
    exact ⟨add_le_add ha hc,by linarith only [hb,hd]⟩

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.sound_cons
#print axioms Kasumi.PressureBox.above_cons
#print axioms Kasumi.PressureBox.domain_above
#print axioms Kasumi.PressureBox.total_cons
#print axioms Kasumi.PressureBox.closes
#print axioms Kasumi.PressureBox.tilted
#print axioms Kasumi.PressureBox.ordered_sum
