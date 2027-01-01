import medium_system
import medium_potential
import medium_tube

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (S : System H)

/-- A material test equation. No acceleration operator is assumed. -/
def TestMotion (mass : H → H → ℝ) (q v : H) (T : ℝ) (x : ℝ → State H) : Prop :=
  x 0 = start q v ∧ ∀ t ∈ Icc 0 T,
    (x t).1 ∈ Good S.L S.b.region ∧
    HasDerivAt (fun s => (x s).1) (x t).2.1 t ∧
    (∃ a : H, HasDerivAt (fun s => (x s).2.1) a t ∧ ∀ w : H,
      mass a w + work S.L S.b (x t).1 w =
        ⟪applied S (x t).2.1 (x t).2.2,w⟫) ∧
    HasDerivAt (fun s => (x s).2.2) (changes S (x t).2.1 (x t).2.2) t

def Weak := TestMotion S (bilinear S.inertia)

variable [CompleteSpace H]

def acceleration (y : State H) :=
  solveMass S.inertia (applied S y.2.1 y.2.2 - stress S.L S.b y.1)

def field (y : State H) : State H :=
  (y.2.1, acceleration S y, changes S y.2.1 y.2.2)

theorem field_lip (y : State H) (hy : y ∈ valid S) : NearLip (field S) y := by
  have hs := (stress_lip S.L S.b (q:=y.1) hy).comp
    (smooth_lip (f:=fun z : State H => z.1) (x:=y) contDiff_fst.contDiffAt)
  have ha : NearLip (acceleration S) y :=
    (smooth_lip (f:=⇑(solveMass S.inertia))
      (solveMass S.inertia).contDiff.contDiffAt).comp ((applied_lip S y).sub hs)
  exact (smooth_lip (f:=fun z : State H => z.2.1) (contDiff_fst.comp contDiff_snd).contDiffAt).pair
    (ha.pair (changes_lip S y))

theorem acceleration_iff (y : State H) (hy : y ∈ valid S) (a : H) :
    (∀ w, bilinear S.inertia a w + work S.L S.b y.1 w = ⟪applied S y.2.1 y.2.2,w⟫) ↔
      a = acceleration S y := by
  constructor
  · intro h
    apply solve_unique
    intro w
    rw [inner_sub_left,stress_work S.L S.b hy]
    exact eq_sub_of_add_eq (h w)
  · rintro rfl w
    rw [acceleration,solve_work,inner_sub_left,stress_work S.L S.b hy,sub_add_cancel]

variable {S} {q v : H} {T t : ℝ} {x y : ℝ → State H}

theorem weak_iff : Weak S q v T x ↔ Path (field S) (valid S) (start q v) T x := by
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨hi, fun s hs => ?_⟩
    obtain ⟨hg,hq,⟨a,hv,ha⟩,hz⟩ := h s hs
    exact ⟨hg,hq.prodMk ((hv.congr_deriv ((acceleration_iff S (x s) hg a).mp ha)).prodMk hz)⟩
  · rintro ⟨hi,h⟩
    refine ⟨hi, fun s hs => ?_⟩
    obtain ⟨hg,hd⟩ := h s hs
    exact ⟨hg,first_rate hd,⟨_,first_rate (second_rate hd),
      (acceleration_iff S (x s) hg _).mpr rfl⟩,second_rate (second_rate hd)⟩

theorem local_existence (S : System H) (hq : q ∈ Good S.L S.b.region) (v : H) :
    ∃ T > (0:ℝ), ∃ x, Weak S q v T x := by
  obtain ⟨t,ht,x,hx⟩ := local_path (x₀:=start q v) (open_valid S) (field_lip S) hq
  exact ⟨t,ht,x,weak_iff.mpr hx⟩

theorem unique (hx : Weak S q v T x) (hy : Weak S q v T y) : EqOn x y (Icc 0 T) :=
  path_unique (field_lip S) (weak_iff.mp hx) (weak_iff.mp hy)

omit [CompleteSpace H]

theorem kinematic (hx : Weak S q v T x) (ht : t ∈ Icc 0 T) (a : Vec) :
    HasDerivAt (fun s => place S.L (x s).1 a) (displ S.L (x t).2.1 a) t :=
  place_rate S.L (hx.2 _ ht).2.1 a

theorem restrict_time (hx : Weak S q v T x) (ht : t ≤ T) : Weak S q v t x :=
  ⟨hx.1,fun _ hs => hx.2 _ ⟨hs.1,hs.2.trans ht⟩⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.field_lip
#print axioms Kasumi.FreeBoundary.Medium.acceleration_iff
#print axioms Kasumi.FreeBoundary.Medium.weak_iff
#print axioms Kasumi.FreeBoundary.Medium.local_existence
#print axioms Kasumi.FreeBoundary.Medium.unique
#print axioms Kasumi.FreeBoundary.Medium.kinematic
#print axioms Kasumi.FreeBoundary.Medium.restrict_time
