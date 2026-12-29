import ImpactArcProfileProject

/-! The k² projection is uniformly well conditioned even when R is arbitrarily
large. The estimate uses x ≤ A for both R and R². -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.ArcProfile
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open scoped Topology

theorem ratio_variation {k u v x A δ : ℝ} (hk : 0 ≤ k) (hv : 1/8 ≤ v)
    (hx : 0 ≤ x) (ha : x ≤ A) (hu : |u-k| ≤ δ) (hw : |v-k| ≤ δ) :
    |u*x/(1+v*A) - k*x/(1+k*A)| ≤ 16*δ := by
  have hp := hx.trans ha
  have hh : 0 < v := by linarith
  have hc : 0 < 1+v*A := by positivity
  have hd : 0 < 1+k*A := by positivity
  have hz : x/(1+v*A) ≤ 8 := by
    rw [div_le_iff₀ hc]
    nlinarith only [ha,mul_le_mul_of_nonneg_right hv hp]
  have hy : k*A/(1+k*A) ≤ 1 := (div_le_one hd).mpr (by linarith)
  have he : u*x/(1+v*A)-k*x/(1+k*A) =
      x/(1+v*A)*((u-k)+(k-v)*(k*A/(1+k*A))) := by
    field_simp
    ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ x/(1+v*A)),
    show 16*δ = 8*(δ+δ) by ring]
  apply mul_le_mul hz _ (abs_nonneg _) (by norm_num)
  apply (abs_add_le _ _).trans
  refine add_le_add hu ?_
  rw [abs_mul,abs_sub_comm,abs_of_nonneg (by positivity : 0 ≤ k*A/(1+k*A))]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hw

def Near (z : Band) (x e : ℝ) := |z.lo-x| ≤ e ∧ |z.hi-x| ≤ e

theorem projection_near {g : Band} {k x A δ : ℝ} (hk : 0 ≤ k) (hg : g.lo ≤ g.hi)
    (hl : 1/8 ≤ g.lo) (hx : 0 ≤ x) (ha : x ≤ A) (hw : Near g k δ) :
    Near (projectBand g A x) (k*x/(1+k*A)) (16*δ) := by
  rw [project_pair (by linarith) hg hx (hx.trans ha)]
  exact ⟨ratio_variation hk (hl.trans hg) hx ha hw.1 hw.2,
    ratio_variation hk hl hx ha hw.2 hw.1⟩

theorem exact_grid_near (x : ℝ) (b : ℕ) :
    Near (bandGrid (fixed b) (exactBand x)) x (1/(fixed b:ℝ)) := by
  have hp : (0:ℝ) < fixed b := by exact_mod_cast fixed_pos b
  have h (u : Bool) :
      |((if u then ⌈fixed b*x⌉ else ⌊fixed b*x⌋:ℤ):ℝ)/fixed b-x| ≤ 1/(fixed b:ℝ) := by
    rw [div_sub' hp.ne',abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (rounded_gap u _) hp.le
  exact ⟨h false,h true⟩

end Kasumi.Impact.Atlas.Rail.ArcProfile
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.ratio_variation
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.projection_near
#print axioms Kasumi.Impact.Atlas.Rail.ArcProfile.exact_grid_near
