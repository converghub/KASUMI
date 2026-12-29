import ImpactCylinderRimViews

/-! An adversarial physical perturbation exchanges shock and slip heat.
All allowed data change by at most one unit per unit perturbation. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


open scoped Topology

def exchangeMode (p : ℝ) : Channels := ![1+2/p,0,0,0,-2/p]

variable {r c} {p T a b : ℝ}

theorem exchange_bound (hp : 0 < p) (d : View c p a b) :
    |lensForm c d.chamber (exchangeMode p)| ≤ 1 := by
  have he : lensForm c d.chamber (exchangeMode p) =
      (p+2-2*d.chamber.span 1)/p := by
    simp [lensForm,exchangeMode]
    field_simp
    ring
  rw [he,abs_le,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith [d.seam.1,d.seam.2]

theorem scan_law (hr : InteriorRun r c T) (hb : Band c a b) (d : View c p a b) :
    scan r f c p T a b d =
      (d.high-d.low)/(b-a) * lensForm c d.chamber (physicalChannels (report r f c v T a b)) := by
  rw [div_mul_eq_mul_div,eq_div_iff (sub_pos.mpr hb.ordered).ne',mul_comm]
  exact shape_scaled f v d.frame hr hb.ordered _ d.interval

theorem scan_difference (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b)
    {q : Rig} {g : Profile} (hq : InteriorRun q c T) {t : ℝ}
    (he : physicalChannels (report q g c v T a b) =
      physicalChannels (report r f c v T a b) + t • exchangeMode p)
    (d : View c p a b) :
    |scan r f c p T a b d - scan q g c p T a b d| ≤ |t| := by
  have h : (d.high-d.low)/(b-a) ∈ Icc (0:ℝ) 1 := by
    have hh := sub_pos.mpr hb.ordered
    exact ⟨div_nonneg (sub_nonneg.mpr d.interval.ordered.le) hh.le,(div_le_one hh).mpr d.size⟩
  rw [scan_law f v hr hb d,scan_law g v hq hb d,he,map_add,map_smul,smul_eq_mul,mul_add,
    sub_add_cancel_left,abs_neg,abs_mul,abs_mul,abs_of_nonneg h.1]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h.2).trans
    (mul_le_of_le_one_right (abs_nonneg _) (exchange_bound hp d))

theorem exchange_window (p : ℝ) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ →
      possible r f c v T a b (physicalChannels (report r f c v T a b) + t • exchangeMode p) := by
  let x := physicalChannels (report r f c v T a b)
  have ht : Tendsto (fun t : ℝ => x + t • exchangeMode p) (𝓝 0) (𝓝 x) := by
    have hc : Continuous fun t : ℝ => x + t • exchangeMode p := by fun_prop
    simpa using hc.tendsto 0
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (physical_interior f v hr hb))
  exact ⟨δ/2,half_pos hδ,fun t ht => hd (by rw [Real.dist_eq,sub_zero]; exact ht.trans_lt (half_lt_self hδ))⟩

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.exchange_bound
#print axioms Kasumi.Impact.Atlas.Cylinder.scan_law
#print axioms Kasumi.Impact.Atlas.Cylinder.scan_difference
#print axioms Kasumi.Impact.Atlas.Cylinder.exchange_window
