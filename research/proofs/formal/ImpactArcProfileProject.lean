import ImpactArcProfilePointRun

/-! An interval projection shared by alpha and beta. Its denominator uses
the opposite endpoint from its numerator, as in interval division. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

def projectBand (g : Band) (A x : ℝ) : Band :=
  bandDiv exactOutward (bandMul exactOutward g (exactBand x))
    (bandPlus exactOutward (exactBand 1) (bandMul exactOutward g (exactBand A)))

theorem right_pair {g : Band} (hg : g.lo ≤ g.hi) {x : ℝ} (hx : 0 ≤ x) :
    bandMul exactOutward g (exactBand x) = ⟨g.lo*x,g.hi*x⟩ := by
  have he := mul_le_mul_of_nonneg_right hg hx
  simp only [bandMul,exactBand,exactOutward,min_self,max_self,min_eq_left he,max_eq_right he]

theorem mul_pair {g w : Band} (hp : 0 ≤ g.lo) (hq : 0 ≤ w.lo)
    (hg : g.lo ≤ g.hi) (hw : w.lo ≤ w.hi) :
    bandMul exactOutward g w = ⟨g.lo*w.lo,g.hi*w.hi⟩ := by
  have he := mul_le_mul_of_nonneg_left hw hp
  have hf := mul_le_mul_of_nonneg_left hw (hp.trans hg)
  have hl := mul_le_mul_of_nonneg_right hg hq
  have hr := mul_le_mul_of_nonneg_right hg (hq.trans hw)
  simp only [bandMul,exactOutward,min_eq_left he,max_eq_right he,min_eq_left hf,
    max_eq_right hf,min_eq_left hl,max_eq_right hr]

theorem project_pair {g : Band} (hp : 0 ≤ g.lo) (hg : g.lo ≤ g.hi)
    {x A : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ A) :
    projectBand g A x =
      ⟨g.lo*x/(1+g.hi*A),g.hi*x/(1+g.lo*A)⟩ := by
  rw [projectBand,right_pair hg hx,right_pair hg ha,bandDiv]
  have hu : 0 ≤ g.hi := hp.trans hg
  have hw : 1/(1+g.hi*A) ≤ 1/(1+g.lo*A) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (add_le_add_left (mul_le_mul_of_nonneg_right hg ha) _)
  rw [mul_pair (mul_nonneg hp hx)
    (by change 0 ≤ 1/(1+g.hi*A); positivity) (mul_le_mul_of_nonneg_right hg hx) hw]
  change (⟨g.lo*x*(1/(1+g.hi*A)),g.hi*x*(1/(1+g.lo*A))⟩ : Band) = _
  rw [mul_one_div,mul_one_div]

theorem point_alpha (p : Shape) (R N : ℝ) (b : ℕ) :
    (pointRun p R N b).alpha = projectBand (pointRun p R N b).k2 ((R+1/2)^2) (R^2) := by
  simp only [Request.alpha,Request.base,Request.den,pointRun,atom_add,atom_sq,projectBand]

theorem point_beta (p : Shape) (R N : ℝ) (b : ℕ) :
    (pointRun p R N b).beta = projectBand (pointRun p R N b).k2 ((R+1/2)^2) R := by
  simp only [Request.beta,Request.base,Request.den,pointRun,atom_add,atom_sq,projectBand]

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.right_pair
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.mul_pair
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.project_pair
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.point_alpha
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.point_beta
