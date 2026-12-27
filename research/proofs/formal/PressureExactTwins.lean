import PressureExactOrbit

/-! Real and imaginary parts of a transported vector. -/
noncomputable section
namespace Kasumi.PressureExact
open Finset PressureWork

def pack (a b : ℝ) : ℂ := ⟨a,b⟩
def Twins {V : Type*} (x : ℝ) (y : ℂ) (z u v : Vec V) :=
  ∀ i, Tracks x y (z i) (pack (u i) (v i))

variable {V : Type*} {x : ℝ} {y : ℂ} {r a b s c d : ℝ}

theorem packed_mul (ha : Tracks x y r (pack a b)) (hb : Tracks x y s (pack c d)) :
    Tracks x y (r*s) (pack (a*c-b*d) (a*d+b*c)) :=
  tracks_mul ha hb

theorem packed_scale (ha : Tracks x y r r) (hb : Tracks x y s (pack c d)) :
    Tracks x y (r*s) (pack (r*c) (r*d)) := by
  simpa only [zero_mul,sub_zero,add_zero] using
    packed_mul (show Tracks x y r (pack r 0) from ha) hb

theorem packed_sum {z u v : Vec V} (l : Finset V) (h : Twins x y z u v) :
    Tracks x y (∑ i ∈ l, z i) (pack (∑ i ∈ l, u i) (∑ i ∈ l, v i)) := by
  classical
  induction l using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,sum_empty]; exact tracks_zero
  | @insert i l hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    exact tracks_add (h i) ih

theorem twins_iff (h : Related x y) (ha : Tracks x y r (pack a b))
    (hb : Tracks x y s (pack c d)) : r=s ↔ a=c ∧ b=d :=
  (tracks_eq h ha hb).trans Complex.ext_iff

variable {z u v p q l : Vec V}

theorem reach_twins (h : Reach x y z) : ∃ u v, Twins x y z u v := by
  obtain ⟨w,hw⟩ := h
  exact ⟨fun i => (w i).re,fun i => (w i).im,hw⟩

theorem twins_reach (h : Twins x y z u v) : Reach x y z :=
  ⟨fun i => pack (u i) (v i),h⟩

theorem twins_add (ha : Twins x y z u v) (hb : Twins x y p q l) :
    Twins x y (z+p) (u+q) (v+l) :=
  fun i => tracks_add (ha i) (hb i)

theorem twins_parameter (ha : Twins x y z u v) :
    Twins x y (x • z) (y.re • u-y.im • v) (y.re • v+y.im • u) :=
  fun i => packed_mul (a:=y.re) (b:=y.im) tracks_parameter (ha i)

theorem twins_eq (h : Related x y) (ha : Twins x y z u v) (hb : Twins x y p q l)
    (he : z=p) : u=q ∧ v=l := by
  have hh i := (twins_iff h (ha i) (hb i)).mp (congrFun he i)
  exact ⟨funext (fun i => (hh i).1),funext (fun i => (hh i).2)⟩

theorem twins_real (ha : Twins x y z u v) (hy : y.im=0) : v=0 :=
  funext (fun i => tracks_real (ha i) hy)

theorem twins_zero (h : Related x y) (ha : Twins x y z u v) (hu : u=0) (hv : v=0) :
    z=0 := by
  subst u v
  exact funext (fun i => (tracks_iff h (ha i)).mpr rfl)

variable [Fintype V]

theorem twins_dot (ha : Twins x y z u v) (hb : Twins x y p q l) :
    Tracks x y (dot V z p) (pack (dot V u q-dot V v l) (dot V u l+dot V v q)) := by
  simp only [dot_sum,←sum_sub_distrib,←sum_add_distrib]
  exact packed_sum _ (fun i => packed_mul (ha i) (hb i))

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.packed_mul
#print axioms Kasumi.PressureExact.packed_scale
#print axioms Kasumi.PressureExact.packed_sum
#print axioms Kasumi.PressureExact.twins_iff
#print axioms Kasumi.PressureExact.reach_twins
#print axioms Kasumi.PressureExact.twins_reach
#print axioms Kasumi.PressureExact.twins_add
#print axioms Kasumi.PressureExact.twins_parameter
#print axioms Kasumi.PressureExact.twins_eq
#print axioms Kasumi.PressureExact.twins_real
#print axioms Kasumi.PressureExact.twins_zero
#print axioms Kasumi.PressureExact.twins_dot
