import PressureExactMean
import PressureExactPressure

/-! A component projection after one ordinary CG solve gives an adapted endpoint pressure. Any two adapted solutions have the same contact value and the same storage derivative. -/
namespace Kasumi.PressureExact
open Finset PressureWork
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
   {a : Data V E} (l : Labels a) {g k : Mesh V E} {s t : QVec V}
   (hg : Matches a s g) (hk : Matches a t k)

include hg hk

theorem component_adapted {u : Vec E} {z : Vec V} (hz : Solves g u z) :
    Adapted g k u (z-shifts l g.s k.s z) := by
  have hs : SameLayout g k := ⟨hg.src.trans hk.src.symm,hg.dst.trans hk.dst.symm⟩
  constructor
  · rw [Solves,map_sub,(PressureWork.null ..).mpr (zero_shift l hg z),sub_zero]
    exact hz
  intro h hi
  have ht : G k h=0 := by rw [←common_G _ _ hs,hi.1]
  rw [PressureWork.residual,←common_B _ _ hs,map_sub,net_mem g u h hi,stiffness,ht,
    map_zero,LinearMap.zero_apply,zero_add,zero_sub,neg_eq_zero,bil_sum]
  simp only [Pi.sub_apply]
  rw [←sum_fiberwise univ l.label]
  exact sum_eq_zero (fun j _ => weighted_bucket l hg z j h hi)

variable (c : Engine a)

def baseTable (c : Engine a) (s : QVec V) :=
  (statesQ c.cache (action c s) (netQ c a.u) (Fintype.card V)).x

def shiftedTable (l : Labels a) (c : Engine a) (s t : QVec V) :=
  let z := baseTable c s
  c.cache.save (z.get-shifts l s t z.get)

omit hk in
theorem base_table : embed (baseTable c s).get=solution g (embed a.u) 0 :=
  solve_embed c hg

theorem shifted_table :
    Adapted g k (embed a.u) (embed (shiftedTable l c s t).get) := by
  have hp : Solves g (embed a.u) (embed (baseTable c s).get) := by
    rw [base_table hg c]
    exact solved ..
  simp only [shiftedTable,c.cache.law,embed_sub,shift_embed,←hg.coeff,←hk.coeff]
  exact component_adapted l hg hk hp

omit hg hk

omit [DecidableEq V] in
theorem equal_adapted (hs : SameLayout g k) (hw : g.w=k.w)
    {u : Vec E} {x y : Vec V} (hx : Adapted g k u x) (hy : Adapted g k u y) :
    dot V x (B g u)=dot V y (B g u) ∧ sqN (k.s-g.s) x=sqN (k.s-g.s) y := by
  have h₀ := show A g x=_ from hx.1
  have h₁ := show A g y=_ from hy.1
  have he := self_adjoint g x y
  rw [h₀,h₁] at he
  have ha := least_endpoint _ _ hs hx _ hy.1
  have hb := least_endpoint _ _ hs hy _ hx.1
  have hh : energy k x=energy k y := by
    linarith only [ha,hb,energy_nn k (x-y),energy_nn k (y-x)]
  rw [energy,energy,storage_increment g k hs hw,storage_increment g k hs hw,
    map_add,map_add,diag_dot,diag_dot,h₀,h₁,he] at hh
  exact ⟨he,add_left_cancel hh⟩

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.component_adapted
#print axioms Kasumi.PressureExact.base_table
#print axioms Kasumi.PressureExact.shifted_table
#print axioms Kasumi.PressureExact.equal_adapted
