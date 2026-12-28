import LargeLowerAtlas

/-! Connect the taper and boundary checks to the analytic capacity conditions. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Cert.Atlas
variable {m h w : ℕ} [NeZero h] [NeZero w]
variable (A : Atlas) (hs : 0 < A.S) (hd : 0 < A.D) (he : 0 < A.E)

structure Checked (m h w : ℕ) : Prop where
  scale : 0 < A.S
  dx : 0 < A.D
  dy : 0 < A.E
  X0 : ∀ j, A.X j 0=0
  Y0 : A.Y 0=0
  Xend : ∀ j, height (A.X j) w m = 0
  Yend : height A.Y h (2*m) = 0
  last : A.discrepancy h (2*m)=0
  Y : every (A.testY h) (2*m+1)=true
  X : every (A.testX w) (m+1)=true

theorem valid (hc : A.Checked m h w) : (A.layout m h w).Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,fun y hy => A.vertical hc.scale hc.dy y
    (test hc.Y y (by omega)),fun x hx => A.horizontal hc.scale hc.dx x (test hc.X x (by omega))⟩
  · intro j
    simp [layout,interp,hc.X0]
  · simp [layout,interp,hc.Y0]
  · intro j i
    simp only [layout,interp]
    positivity
  · intro i
    simp only [layout,interp]
    positivity
  · intro j
    simp only [layout,height_eq,hc.Xend,Nat.cast_zero,zero_div]
  · simp only [layout,height_eq,hc.Yend,Nat.cast_zero,zero_div]
  · rw [← abs_eq_zero,A.dev_eq hc.scale hc.dy,hc.last,Nat.cast_zero,zero_div]
  · simp only [layout]
    positivity
  intro j
  simp only [layout]
  positivity

omit [NeZero h] in
theorem goal_val {b : ℕ} (hb : A.B w m = b) (p : ℕ) :
    (A.layout m h w).goal p =
      2*(m:ℝ)*(A.e/A.S:ℝ)*drift h w p*(b/(2*A.D):ℝ) := by
  rw [Layout.goal,A.B_eq,hb]
  rfl

end Cert.Atlas

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Cert.Atlas.valid
#print axioms Kasumi.Grid.Large.Cert.Atlas.goal_val
