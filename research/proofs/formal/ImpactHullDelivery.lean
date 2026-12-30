import ImpactHullApp
import ImpactHullExample

/-! Publish a decimal lower limit rounded conservatively. The exact rational endpoints also determine the real-arithmetic cost at each centre. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

open Bracket (Box Holds Inside)
variable {t : ℚ} {n k p : ℕ} {x z : Heat} {a : Atom}

variable {F : Frame n} {b : Probe} {u v : QHeat} {w : Fin n → ℚ} {c R : ℝ}


theorem publish (h : Ready F) (hp : Interior F u) {z : Saved}
    {k : Rate n} {d : Pin} {l r x q : ℚ}
    (hh : Full F b k d l r x) (hr : Rounds l r z) (hq : q ≤ x) :
    Certified F b.atom l r q z := by
  obtain ⟨ha,hb,hc,hd⟩ := certify h hp hh hr
  exact ⟨ha,hb,fun m hm => ⟨(hc m hm).1,fun y w hw =>
    (Rat.cast_le.mpr hq).trans ((hc m hm).2 y w hw)⟩,hq.trans hd⟩

theorem optimal {l r q : ℚ} {z : Saved} (hh : Certified F a l r q z)
    (he : (r-l)/2 = q) (m : Setting) (hm : Allowed m) :
    Physical F m a (((l+r)/2:ℚ):ℝ) (q:ℝ) ∧
    ∀ c R, Physical F m a c R → ↑q ≤ R :=
  ⟨he ▸ hh.1 m,(hh.2.2.1 m hm).2⟩

theorem numerical {l r q u : ℚ} {z : Saved} (hh : Certified F a l r q z)
    (hu : z.allowance ≤ u) (m : Setting) (hm : Allowed m) :
    Found F m ∧ (∀ c R, Physical F m a c R → ↑q ≤ R) ∧
    ∀ c, Holds z.center c → Physical F m a c ↑u := by
  refine ⟨(hh.2.2.1 m hm).1,(hh.2.2.1 m hm).2,?_⟩
  intro c hc x k g ht ho
  exact (hh.2.1 m c hc _ _ _ ht ho).trans (Rat.cast_le.mpr hu)

end Kasumi.Impact.Port.Hull
#print axioms Kasumi.Impact.Port.Hull.publish
#print axioms Kasumi.Impact.Port.Hull.optimal
#print axioms Kasumi.Impact.Port.Hull.numerical
