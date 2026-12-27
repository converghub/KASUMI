import RayOrder

/-! A positive pivot preserves the common sign of real residuals by adding a nonnegative multiple of the first one. -/
noncomputable section
namespace Kasumi.Ray
open Cut Finset PressureScan

variable {n m : ℕ} {x y z u w : ℝ} {c r : ℚ} {s s' : Ordering}
variable {A B : Mat ℚ n} {v : Vec ℝ n}
variable {T : Mat ℚ (n+1)} {V : Vec ℝ (n+1)}

def action (A : Mat ℚ n) (v : Vec ℝ n) (i : Fin n) := ∑ j, (A i j:ℝ)*v j
def err (A : Mat ℚ n) (r : ℚ) (v : Vec ℝ n) (i : Fin n) :=
  action A v i - (r:ℝ)*v i
def Good (A : Mat ℚ n) : Prop := ∀ i j, 0 ≤ A i j
def AllSign (A : Mat ℚ n) (r : ℚ) (v : Vec ℝ n) (s : Ordering) :=
  ∀ i, Sign s (err A r v i)
def cut (T : Mat ℚ (n+1)) (r : ℚ) : Mat ℚ n :=
  fun i j => T i.succ j.succ + T i.succ 0/(r-T 0 0)*T 0 j.succ

theorem keep (h : Good T) (hr : T 0 0<r) : Good (cut T r) :=
  fun _ _ => add_nonneg (h _ _) (mul_nonneg
    (div_nonneg (h _ _) (sub_nonneg.mpr hr.le)) (h _ _))

theorem eliminate (T : Mat ℚ (n+1)) (hr : T 0 0<r) (V : Vec ℝ (n+1)) (i : Fin n) :
    err (cut T r) r (fun j => V j.succ) i=err T r V i.succ+
      ((T i.succ 0:ℝ)/((r:ℝ)-(T 0 0:ℝ)))*err T r V 0 := by
  have hh : (r:ℝ)-(T 0 0:ℝ)≠0 := (sub_pos.mpr (by exact_mod_cast hr)).ne'
  unfold err action cut
  rw [Fin.sum_univ_succ (n:=n) (f:=fun j => (T i.succ j:ℝ)*V j),
      Fin.sum_univ_succ (n:=n) (f:=fun j => (T 0 j:ℝ)*V j)]
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,add_mul,mul_assoc,
    Finset.sum_add_distrib,←Finset.mul_sum]
  field_simp
  ring

theorem consistent (h : Good T) (hr : T 0 0<r) (hV : AllSign T r V s) :
    AllSign (cut T r) r (fun j => V j.succ) s := by
  intro i
  rw [eliminate T hr]
  exact combine (hV _) (hV _) (div_nonneg (by exact_mod_cast h _ _)
    (sub_nonneg.mpr (by exact_mod_cast hr.le)))

end Kasumi.Ray
#print axioms Kasumi.Ray.keep
#print axioms Kasumi.Ray.eliminate
#print axioms Kasumi.Ray.consistent
