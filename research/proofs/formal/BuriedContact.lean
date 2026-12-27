import BuriedExpansion
import BuriedFront

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
open MovingPatch
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D : ℝ) (b : ℝ → ℝ) (y α r : ℝ) (hr : r^2=1)
    (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

def right : V → ℝ := ![1,0,0]

structure Material (G : I → StiffPhase.EOS) (z : ℝ) (l q : I → State V) : Prop where
  front : ∀ i, FrontHeat.Admissible (G i) right z (l i) (q i)
  mass : ∀ i, NormalTrace.j right z (l i) = 0
  reversible : ∀ i, FrontHeat.revBoth (G i) right z (l i) (q i) = 0
  heating : ∀ i, FrontHeat.shockBoth (G i) right z (l i) (q i) = 0

theorem material (G : I → StiffPhase.EOS) (z : ℝ) (l q : I → State V)
    (hp : ∀ i, (l i).p = (q i).p) (hu : ∀ i, (l i).v 0 = z) (hv : ∀ i, (q i).v 0 = z) :
    Material G z l q := by
  have hn (x : State V) : NormalTrace.u right x = x.v 0 := by
    simp [NormalTrace.u,right,Fin.sum_univ_three]
  have hl (i : I) : NormalTrace.j right z (l i) = 0 := by
    simp [NormalTrace.j,hn,hu]
  have hr (i : I) : NormalTrace.j right z (q i) = 0 := by
    simp [NormalTrace.j,hn,hv]
  refine ⟨fun i => ⟨⟨(hl i).trans (hr i).symm,?_,?_⟩,by simp [right,Fin.sum_univ_three],
    .inr ⟨hp i,.inr (hl i)⟩⟩,hl,?_,?_⟩
  · intro k
    simp [hl,hr,FrontHeat.p,hp]
  · simp [hn,hu,hv,FrontHeat.p,hp]
  · intro i
    rw [FrontHeat.revBoth,if_pos (hp i).le,FrontHeat.rev,hl,zero_mul]
  intro i
  rw [FrontHeat.shockBoth,if_pos (hp i).le,FrontHeat.shock,hl,zero_mul]

theorem inner_contact (t : ℝ) :
    Material (g L hL) (D-r) (value D b y (inlet h α r) t (r*meet a p t))
      (value D b y (buffer a α r) t (r*meet a p t)) :=
  material _ _ _ _ (fun _ => rfl) (fun _ => (sub_eq_add_neg D r).symm)
    (fun _ => (sub_eq_add_neg D r).symm)

include ht in
theorem outer_contact :
    Material (g L hL) (D-r) (value D b y (buffer a α r) t (r*outer t))
      (value D b y (ambient r) t (r*outer t)) := by
  refine material _ _ _ _ ?_ ?_ ?_
  · intro i; rfl
  · intro i; exact (sub_eq_add_neg D r).symm
  intro i
  change D + thin t*(r*outer t-2*r)=_
  unfold outer
  linear_combination -r*reciprocal ht.1

theorem exterior (t : ℝ) :
    value D b y (ambient r) t (r*2) = state (thin_pos t) zero_lt_one D (b y) (amp t) := by
  simp [value,ambient,mul_comm]

theorem glue (z t : ℝ) :
    value D b y (ambient r) t (r*2) = value D b y (ambient z) t (z*2) := by
  rw [exterior,exterior]

end Kasumi.Buried
#print axioms Kasumi.Buried.material
#print axioms Kasumi.Buried.inner_contact
#print axioms Kasumi.Buried.outer_contact
#print axioms Kasumi.Buried.exterior
#print axioms Kasumi.Buried.glue
