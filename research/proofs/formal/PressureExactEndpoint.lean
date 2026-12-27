import PressureExactNormal
import PressureWorkBoundary

/-! One symmetric block solve implements the optimal endpoint gauge even when storage activates on a floating component. -/
noncomputable section
namespace Kasumi.PressureExact
open Finset PressureWork

variable {V E : Type*}

def fstVec {R : Type*} (z : V ⊕ V → R) : V → R := fun i => z (.inl i)
def sndVec {R : Type*} (z : V ⊕ V → R) : V → R := fun i => z (.inr i)

variable [Fintype V] [Fintype E] (g k : Mesh V E) (u : Vec E)

def blockSystem : Vec (V ⊕ V) →ₗ[ℝ] Vec (V ⊕ V) where
  toFun z := Sum.elim (A k (fstVec z)+A g (sndVec z)) (A g (fstVec z))
  map_add' z w := by
    have hf : fstVec (z+w)=fstVec z+fstVec w := rfl
    have hs : sndVec (z+w)=sndVec z+sndVec w := rfl
    rw [hf,hs,map_add,map_add,map_add,add_add_add_comm]
    funext i
    cases i <;> rfl
  map_smul' a z := by
    have hf : fstVec (a • z)=a • fstVec z := rfl
    have hs : sndVec (a • z)=a • sndVec z := rfl
    rw [hf,hs,map_smul,map_smul,map_smul,←smul_add]
    funext i
    cases i <;> rfl

def blockTarget := Sum.elim (B k u) (B g u)
def adjusted := fstVec (normalSolve (blockSystem g k) (blockTarget g k u))

theorem block_form (x y : Vec (V ⊕ V)) :
    dot (V ⊕ V) x (blockSystem g k y) =
    dot V (fstVec x) (A k (fstVec y))+dot V (fstVec x) (A g (sndVec y))+
      dot V (sndVec x) (A g (fstVec y)) := by
  rw [←map_add,dot_sum,Fintype.sum_sum_type,dot_sum,dot_sum]
  rfl

theorem block_symmetric : symmetricMap (blockSystem g k) := by
  intro x y
  rw [block_form,block_form,self_adjoint k (fstVec x),self_adjoint g (fstVec x),
    self_adjoint g (sndVec x)]
  abel

omit [Fintype V] in
theorem block_spec (x : Vec (V ⊕ V)) :
    blockSystem g k x=blockTarget g k u ↔
      A g (sndVec x)=PressureWork.residual k u (fstVec x) ∧ Solves g u (fstVec x) := by
  rw [PressureWork.residual,eq_sub_iff_add_eq',Solves]
  constructor
  · intro he
    exact ⟨congrArg fstVec he,congrArg sndVec he⟩
  rintro ⟨he,hf⟩
  funext i
  cases i with
  | inl i => exact congrFun he i
  | inr i => exact congrFun hf i

theorem block_possible (hs : SameLayout g k) :
    blockTarget g k u ∈ LinearMap.range (blockSystem g k) := by
  obtain ⟨z,hz,hk⟩ := adapt g k hs u
  obtain ⟨w,hw⟩ := (load_iff g _).mp hk
  exact ⟨Sum.elim z w,(block_spec g k u _).mpr ⟨hw,hz⟩⟩

theorem adjusted_correct (hs : SameLayout g k) :
    Adapted g k u (adjusted g k u) := by
  have he := normal_exact _ (block_symmetric g k) _ (block_possible g k u hs)
  obtain ⟨hh,hz⟩ := (block_spec g k u _).mp he
  exact ⟨hz,(load_iff g _).mpr ⟨_,hh⟩⟩

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.block_form
#print axioms Kasumi.PressureExact.block_symmetric
#print axioms Kasumi.PressureExact.block_spec
#print axioms Kasumi.PressureExact.block_possible
#print axioms Kasumi.PressureExact.adjusted_correct
