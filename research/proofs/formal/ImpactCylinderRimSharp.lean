import ImpactCylinderRimAmbiguity

/-! Sharp local risk. The lower bound gives the competitor all allowed
views in all frames. The upper bound uses only five views in one frame.
The width condition is sufficient for joint optimality of this design. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


def frontRisk (r : Rig) (f : Profile) (c : Arc) (v : Vec) (p T a b ε : ℝ)
    (F : (View c p a b → ℝ) → ℝ) (R : ℝ) :=
  ∀ q g, Alternative r f c v T q g → ∀ y : View c p a b → ℝ,
    (∀ d, |y d - scan q g c p T a b d| ≤ ε) → |F y - (report q g c v T a b).front| ≤ R

def jointRisk (r : Rig) (f : Profile) (c : Arc) (v : Vec) (p T a b ε : ℝ)
    (F : (View c p a b → ℝ) → Channels) (R : ℝ) :=
  ∀ q g, Alternative r f c v T q g → ∀ y : View c p a b → ℝ,
    (∀ d, |y d - scan q g c p T a b d| ≤ ε) →
      ∀ i, |F y i - physicalChannels (report q g c v T a b) i| ≤ R

variable {r c} {p T a b ε : ℝ}

theorem front_lower (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (0:ℝ) δ, ∀ F R,
      frontRisk r f c v p T a b ε F R → (1+2/p)*ε ≤ R := by
  obtain ⟨δ,hδ,hd⟩ := exchange_window f v p hr hb
  refine ⟨δ,hδ,fun ε hε F R hF => ?_⟩
  have h (t : ℝ) (ht : |t| = ε) :
      |F (scan r f c p T a b) - ((report r f c v T a b).front + t*(1+2/p))| ≤ R := by
    obtain ⟨q,g,hq,hg⟩ := hd t (ht.le.trans hε.2)
    have hk := hF q g hq (scan r f c p T a b) fun d =>
      (scan_difference f v hp hr hb hq.admissible hg d).trans ht.le
    have he : (report q g c v T a b).front =
        (report r f c v T a b).front + t*(1+2/p) := congrFun hg 0
    rwa [he] at hk
  have hp' := (abs_le.mp (h ε (abs_of_nonneg hε.1))).1
  have hn := (abs_le.mp (h (-ε) (by rw [abs_neg,abs_of_nonneg hε.1]))).2
  linarith

theorem front_upper (hp : 0 < p) (hb : Band c a b) :
    frontRisk r f c v p T a b ε (fun y => fromFive v hp hb y 0) ((1+2/p)*ε) := by
  intro q g hq y hy
  have hh := hq.admissible
  exact compact_upper g v hp hb hh.fixed hh.start (hh.duration.le.trans (min_le_left _ _))
    (y:=fun k => y (selected v hp hb k)) (ε:=ε) (fun k => hy _) 0

theorem joint_upper (hp : 0 < p) (hw : 8612/1007 ≤ p) (hb : Band c a b) (hε : 0 ≤ ε) :
    jointRisk r f c v p T a b ε (fromFive v hp hb) ((1+2/p)*ε) := by
  intro q g hq y hy i
  have hh := hq.admissible
  exact (compact_upper g v hp hb hh.fixed hh.start (hh.duration.le.trans (min_le_left _ _))
    (y:=fun k => y (selected v hp hb k)) (ε:=ε) (fun k => hy _) i).trans
      (mul_le_mul_of_nonneg_right ((joint_factor_iff hp).mpr hw i) hε)

theorem optimal_views (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (0:ℝ) δ,
      frontRisk r f c v p T a b ε (fun y => fromFive v hp hb y 0) ((1+2/p)*ε) ∧
      (∀ F R, frontRisk r f c v p T a b ε F R → (1+2/p)*ε ≤ R) ∧
      (8612/1007 ≤ p → jointRisk r f c v p T a b ε (fromFive v hp hb) ((1+2/p)*ε)) ∧
      ∀ F R, jointRisk r f c v p T a b ε F R → (1+2/p)*ε ≤ R := by
  obtain ⟨δ,hδ,hd⟩ := front_lower f v hp hr hb
  exact ⟨δ,hδ,fun ε hε => ⟨front_upper f v hp hb,hd ε hε,
    fun hw => joint_upper f v hp hw hb hε.1,
    fun F R hF => hd ε hε (fun y => F y 0) R (fun q g hq y hy => hF q g hq y hy 0)⟩⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.front_lower
#print axioms Kasumi.Impact.Atlas.Cylinder.front_upper
#print axioms Kasumi.Impact.Atlas.Cylinder.joint_upper
#print axioms Kasumi.Impact.Atlas.Cylinder.optimal_views
