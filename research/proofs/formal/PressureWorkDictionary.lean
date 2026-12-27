import PressureWorkFit
import PressureWorkCircle

/-! Optimize both the lower trial and the upper certificate. Independent coefficients use zero-padded columns. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable {I : Type*} [Fintype I] (x : I → Joint V E)

variable (z : Joint V E) (v : I → Vec V) (a : Vec I)

def directions := fun i => z-x i+lift g (v i)
def combined := z-synth (fun i => z-x i) a
def tested := ∑ i, a i • v i
def fittedWeights := fit g (directions g x z v) z

theorem projection_error :
    square g (z-synth x a) = square g (z-synth x (fit g x z))+
      square g (synth x (fit g x z-a)) := by
  let c := fit g x z
  have he : z-synth x a = synth x (c-a)+(z-synth x c) := by rw [map_sub]; abel
  rw [he,square_add,fit_orth g x z (c-a),mul_zero,add_zero,add_comm]

omit [Fintype V] [Fintype E] in
theorem mix_identity :
    combined x z a = (1-∑ i, a i) • z + synth x a := by
  simp only [combined,synthesis,smul_sub,sum_sub_distrib,←sum_smul,sub_smul,one_smul]
  abel

omit [Fintype V] in
theorem mix_valid {u : Vec E} {p : Vec V}
    (hz : Carries g u p z) (hx : ∀ i, Carries g u p (x i)) :
    Carries g u p (combined x z a) := by
  rw [Carries,combined,map_sub,synthesis,map_sum]
  simp only [map_smul,map_sub,show load g z=_ from hz,
    show ∀ i, load g (x i)=residual g u p from hx,sub_self,smul_zero,sum_const_zero,sub_zero]

omit [Fintype V] [Fintype E] in
theorem both_maps :
    combined x z a-lift g (tested v a) = z-synth (directions g x z v) a := by
  simp only [combined,tested,synthesis,directions,map_sum,map_smul,smul_add,sum_add_distrib]
  abel

theorem width_exact :
    let b := fittedWeights g x z v
    mismatch g (combined x z a) (tested v a) =
      mismatch g (combined x z b) (tested v b) +
      square g (synth (directions g x z v) (b-a)) := by
  simp only [mismatch,both_maps,fittedWeights]
  exact projection_error ..

theorem width_min :
    let b := fittedWeights g x z v
    mismatch g (combined x z b) (tested v b) ≤ mismatch g (combined x z a) (tested v a) := by
  rw [width_exact]
  exact le_add_of_nonneg_right (positive ..)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.projection_error
#print axioms Kasumi.PressureWork.mix_identity
#print axioms Kasumi.PressureWork.mix_valid
#print axioms Kasumi.PressureWork.both_maps
#print axioms Kasumi.PressureWork.width_exact
#print axioms Kasumi.PressureWork.width_min
