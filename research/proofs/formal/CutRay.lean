import CutPivot

namespace Kasumi.Cut
open Finset
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

abbrev Line (F : Type*) (n : ℕ) := Mat F n × Mat F n
def atValue (A : Line F n) (c : F) (i j : Fin n) := (1-c)*A.1 i j+c*A.2 i j
def allowed (A : Line F n) (c : F) := ∀ v, 0 ≤ q (atValue A c) v

def compareOne (A : Line F n) (c : F) : Ordering :=
  match witness n (atValue A c) with
  | none => .eq
  | some w => if q A.1 w < q A.2 w then .lt else .gt

def group : List (Line F n) → F → Ordering
  | [], _ => .eq
  | A::L, c =>
    match compareOne A c with
    | .eq => group L c
    | o => o

def Statement (S : F → Prop) (c : F) (o : Ordering) : Prop :=
  match o with
  | .eq => S c
  | .lt => ∀ x, S x → c < x
  | .gt => ∀ x, S x → x < c

def Kind (L : List (Line F n)) (c : F) := ∀ A ∈ L, allowed A c

variable (A : Line F n) (c : F)
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem affine (w : Vec F n) :
    q (atValue A c) w = (1-c)*q A.1 w+c*q A.2 w := by
  simp only [q,atValue,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem compare_exact : Statement (allowed A) c (compareOne A c) := by
  have h := correct (atValue A c)
  unfold compareOne
  cases he : witness n (atValue A c) with
  | none =>
    rw [he] at h
    exact h
  | some w =>
    rw [he] at h
    change q (atValue A c) w < 0 at h
    rw [affine] at h
    dsimp only
    split_ifs with hr
    · intro x hx
      have hv := hx w
      rw [affine] at hv
      by_contra! hd
      linarith only [h,hv,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hr.le)]
    intro x hx
    have hv := hx w
    rw [affine] at hv
    by_contra! hd
    linarith only [h,hv,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr (le_of_not_gt hr))]

theorem group_exact (L : List (Line F n)) :
    Statement (Kind L) c (group L c) := by
  induction L with
  | nil =>
    intro B hB
    simp at hB
  | cons B L ih =>
    rw [group]
    have hh := compare_exact B c
    cases he : compareOne B c <;> rw [he] at hh
    · exact fun x hx => hh x (hx B List.mem_cons_self)
    · cases hv : group L c <;> rw [hv] at ih
      · exact fun x hx => ih x fun C hC => hx C (List.mem_cons_of_mem _ hC)
      · intro C hC
        rcases List.mem_cons.mp hC with rfl|hC
        · exact hh
        exact ih _ hC
      exact fun x hx => ih x fun C hC => hx C (List.mem_cons_of_mem _ hC)
    exact fun x hx => hh x (hx B List.mem_cons_self)

end Kasumi.Cut
#print axioms Kasumi.Cut.affine
#print axioms Kasumi.Cut.compare_exact
#print axioms Kasumi.Cut.group_exact
