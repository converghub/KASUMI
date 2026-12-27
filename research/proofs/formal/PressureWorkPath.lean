import PressureWorkLocal

/-! One saved pressure on an entire affine segment of face, storage, and load coefficients. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable (k : Mesh V E) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)

theorem positive_mix {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : b ∈ Set.Icc (0:ℝ) 1) :
    0 < (1-b)*u+b*v := by
  rcases h.1.eq_or_lt with he|hp
  · simpa [←he]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h.2) hu.le)
    (mul_pos hp hv)

def interpolate (hb : b ∈ Set.Icc (0:ℝ) 1) : Mesh V E where
  src := g.src
  dst := g.dst
  w := convex b g.w k.w
  s := convex b g.s k.s
  pos e := by
    rw [convex_value]
    exact positive_mix (g.pos e) (k.pos e) hb
  nn i := by
    rw [convex_value]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hb.2) (g.nn i)) (mul_nonneg hb.1 (k.nn i))

def SameLayout := g.src=k.src ∧ g.dst=k.dst

omit [Fintype V] in
theorem common_B (h : SameLayout g k) : B g = B k := by
  apply LinearMap.ext
  intro f
  funext i
  simp only [net,degreeWeight,h.1,h.2]

omit [Fintype V] [Fintype E] in
theorem common_G (h : SameLayout g k) : G g = G k := by
  ext p e
  rw [grad,grad,h.1,h.2]

omit [Fintype V] [Fintype E] in
theorem path_jump (hs : SameLayout g k) (p : Vec V) :
    J (interpolate g k hb) p=convex b (J g p) (J k p) := by
  funext e
  rw [mem_J,convex_value,mem_J,mem_J,←common_G g k hs]
  change convex b g.w k.w e*G g p e=_
  rw [convex_value]
  ring

omit [Fintype V] [Fintype E] in
theorem path_store (p : Vec V) :
    S (interpolate g k hb) p=convex b (S g p) (S k p) := by
  funext i
  rw [mem_S,convex_value,mem_S,mem_S]
  change convex b g.s k.s i*p i=_
  rw [convex_value]
  ring

omit [Fintype V] in
theorem path_A (hs : SameLayout g k) (p : Vec V) :
    A (interpolate g k hb) p=convex b (A g p) (A k p) := by
  rw [applyA,path_jump g k hb hs,path_store,applyA,applyA,←common_B g k hs]
  change B g _+_=_
  simp only [convex,map_add,map_smul]
  module

omit [Fintype V] in
theorem path_residual (hs : SameLayout g k) (u v : Vec E) (p : Vec V) :
    residual (interpolate g k hb) (convex b u v) p=
      convex b (residual g u p) (residual k v p) := by
  rw [residual,path_A g k hb hs,residual,residual,←common_B g k hs]
  change B g _-_=_
  simp only [convex,map_add,map_smul]
  module

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.positive_mix
#print axioms Kasumi.PressureWork.common_B
#print axioms Kasumi.PressureWork.common_G
#print axioms Kasumi.PressureWork.path_jump
#print axioms Kasumi.PressureWork.path_store
#print axioms Kasumi.PressureWork.path_A
#print axioms Kasumi.PressureWork.path_residual
