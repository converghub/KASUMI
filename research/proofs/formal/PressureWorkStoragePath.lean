import PressureWorkPathLaw

/-! Increasing storage at fixed conductance and load produces a sharp quarter-square bound. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable (k : Mesh V E) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
  (hs : SameLayout g k) {u v : Vec E} {x y q : Vec V}
  (hx : Solves g u x) (hy : Solves k v y)
  (hq : Solves (interpolate g k hb) (convex b u v) q)

omit [Fintype V] [Fintype E] in
theorem same_J (hs : SameLayout g k) (hw : g.w=k.w) :
    J g=J k := by rw [J,J,W,W,hw,common_G g k hs]

omit [Fintype V] in
theorem storage_increment (hs : SameLayout g k) (hw : g.w=k.w) (z : Vec V) :
    A k z=A g z+diagonal (k.s-g.s) z := by
  rw [applyA,applyA,common_B g k hs,same_J g k hs hw]
  funext i
  simp only [Pi.add_apply,mem_S]
  change _=_+(k.s i-g.s i)*z i
  ring

variable (hw : g.w=k.w) (hy' : Solves k u y)
include hs hw hx hy'

theorem storage_sphere :
    energy g (x-y)+sqN (k.s-g.s) (y-(1/2:ℝ) • x)=sqN (k.s-g.s) x/4 := by
  have he : A g (x-y)=diagonal (k.s-g.s) y := by
    rw [map_sub,show A g x=_ from hx,common_B g k hs,←show A k y=_ from hy',
      storage_increment g k hs hw]
    abel
  rw [energy,he,diag_dot,sq_sub,sq_scale,map_smul,smul_eq_mul,map_sub,
    LinearMap.sub_apply,commute (k.s-g.s) x y]
  unfold sqN
  ring

theorem storage_gain (hm : ∀ i, g.s i ≤ k.s i) :
    energy g (x-y) ≤ sqN (k.s-g.s) x/4 ∧
    sqN (R g) (corrected g u x-corrected k u y) ≤ sqN (k.s-g.s) x/4 := by
  have hn (i : V) : 0 ≤ (k.s-g.s) i := sub_nonneg.mpr (hm i)
  have he := (le_add_of_nonneg_right (sq_nonnegative (y-(1/2:ℝ) • x) hn)).trans_eq
    (storage_sphere g k hs hx hw hy')
  refine ⟨he,?_⟩
  rw [corrected,corrected,←same_J g k hs hw,
    show u-J g x-(u-J g y)=J g y-J g x by abel,←map_sub]
  rw [energy_swap,expandedJ] at he
  exact (le_add_of_nonneg_right (sq_nonnegative _ g.nn)).trans he

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.same_J
#print axioms Kasumi.PressureWork.storage_increment
#print axioms Kasumi.PressureWork.storage_sphere
#print axioms Kasumi.PressureWork.storage_gain
