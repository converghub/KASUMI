import PressureWorkRange

noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

variable {V E : Type*} (g : Mesh V E)
def Near (i j : V) := ∃ e, g.src e=i ∧ g.dst e=j
def Linked (i j : V) := Relation.EqvGen (Near g) i j
def Anchored := ∀ i, ∃ j, Linked g i j ∧ 0 < g.s j

theorem endpoint (e : E) : Linked g (g.src e) (g.dst e) :=
  .rel _ _ ⟨e,rfl,rfl⟩

theorem same_component (e : E) (i : V) : Linked g i (g.src e) ↔ Linked g i (g.dst e) :=
  ⟨fun h => .trans _ _ _ h (endpoint g e),
   fun h => .trans _ _ _ h (.symm _ _ (endpoint g e))⟩

theorem locally_constant {p : Vec V} (h : G g p = 0) {i j : V} (hl : Linked g i j) :
    p i=p j := by
  induction hl with
  | rel i j he =>
    obtain ⟨e,rfl,rfl⟩ := he
    exact (sub_eq_zero.mp (show p (g.dst e)-p (g.src e)=0 from congrFun h e)).symm
  | refl i => rfl
  | symm i j he ih => exact ih.symm
  | trans i j k he hh ih ik => exact ih.trans ik

theorem anchored_zero (ha : Anchored g) {p : Vec V} (h : invisible g p) : p=0 := by
  funext i
  obtain ⟨j,hj,hp⟩ := ha i
  rw [locally_constant g h.1 hj]
  exact (mul_eq_zero.mp (show g.s j*p j=0 from congrFun h.2 j)).resolve_left hp.ne'

theorem ungrounded (ha : ¬Anchored g) : ∃ p, p ≠ 0 ∧ invisible g p := by
  unfold Anchored at ha
  push_neg at ha
  obtain ⟨i,hi⟩ := ha
  let p := fun j => if Linked g i j then (1:ℝ) else 0
  refine ⟨p,?_,?_,?_⟩
  · have h : p i=1 := if_pos (.refl _)
    intro he
    rw [he,Pi.zero_apply] at h
    exact zero_ne_one h
  · funext e
    simp only [grad,p,same_component,sub_self,Pi.zero_apply]
  funext j
  rw [mem_S]
  unfold p
  split_ifs with hj
  · rw [le_antisymm (hi j hj) (g.nn j),zero_mul]; rfl
  rw [mul_zero]; rfl

variable [Fintype V] [Fintype E]
theorem injective_iff : Function.Injective (A g) ↔ Anchored g := by
  constructor
  · intro hinj
    by_contra hh
    obtain ⟨p,hp,he⟩ := ungrounded g hh
    exact hp (hinj (((null g p).mpr he).trans (map_zero _).symm))
  intro ha p q he
  exact sub_eq_zero.mp (anchored_zero g ha ((null g _).mp (by rw [map_sub,he,sub_self])))

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.endpoint
#print axioms Kasumi.PressureWork.same_component
#print axioms Kasumi.PressureWork.locally_constant
#print axioms Kasumi.PressureWork.anchored_zero
#print axioms Kasumi.PressureWork.ungrounded
#print axioms Kasumi.PressureWork.injective_iff
