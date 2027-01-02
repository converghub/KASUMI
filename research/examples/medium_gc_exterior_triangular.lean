import medium_gc_exterior
import medium_triangular

/-! Triangular displacements give moving exterior frames with no
amplitude restriction. The placement inside the body can be different. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable {S : Kernel G}

/-- Each substitution settles one more coordinate, so three substitutions
suffice in three dimensions even when the profiles are nonlinear. -/
theorem triangular_preimage (ht : Triangular S) (a : G) (y : Vec) :
    place S a ((fun z => y - displ S a z)^[3] y) = y := by
  let F := fun z => y - displ S a z
  have stable (n : ℕ) : ∀ i : Axis, i.val < n → (F^[n] y) i = F (F^[n] y) i := by
    induction n with
    | zero => exact fun i hi => (Nat.not_lt_zero i.val hi).elim
    | succ n ih =>
      intro i hi
      rw [Function.iterate_succ_apply']
      have he := ht i (F^[n] y) (F (F^[n] y))
        (fun j hj => ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)))
      simp only [F,Pi.sub_apply,displ,he]
  have he : F^[3] y = F (F^[3] y) := funext fun i => stable 3 i i.isLt
  exact eq_sub_iff_add_eq.mp he

theorem triangular_bijective (ht : Triangular S) (a : G) :
    Function.Bijective (place S a) :=
  ⟨triangular_injective S ht a,fun y => ⟨_,triangular_preimage ht a y⟩⟩

def triangular_homeomorph (ht : Triangular S) (a : G) : Vec ≃ₜ Vec :=
  (Equiv.ofBijective (place S a) (triangular_bijective ht a)).toHomeomorphOfContinuousOpen
    (place_smooth S a).continuous
    (local_of_positive (L := S) (q := a) fun x => by rw [triangular_volume S ht]; exact one_pos).isOpenMap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : Kernel H} {b : Body}

def exterior_triangular (ht : Triangular S) (a : H → G)
    (he : ∀ q x, x ∉ b.region → place L q x = place S (a q) x) : Exterior L b where
  frame q := triangular_homeomorph ht (a q)
  smooth q := (place_smooth S (a q)).of_le (by norm_num)
  positive q x := by
    change 0 < (fderiv ℝ (place S (a q)) x).det
    rw [place_det,triangular_volume S ht]
    exact one_pos
  outside := he

def exterior_shear (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (a : H → ℝ)
    (he : ∀ q x, x ∉ b.region → place L q x = place (shearKernel f hf) (a q) x) :
    Exterior L b :=
  exterior_triangular (shear_triangular f hf) a he

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.triangular_preimage
#print axioms Kasumi.FreeBoundary.Medium.Global.triangular_bijective
