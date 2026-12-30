import ImpactCylinderRimGap

/-! A uniform positive error floor for fewer than five adaptive views.
The perturbations stay in a physical neighborhood independently of the
chosen chambers and their conditioning. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)


open scoped Topology

variable {r c} {p T a b : ℝ}

theorem unit_null (c : Arc) {n : ℕ} (hn : n < 5) (S : Fin n → Lens) :
    ∃ z : Channels, ∃ j, z j = 1 ∧ (∀ i, |z i| ≤ 1) ∧ lensDesign c S z = 0 := by
  obtain ⟨y,hy,he⟩ := null_heat c hn S
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => |y j|) Finset.univ_nonempty
  have hm (i) : |y i| ≤ |y j| := hj i (Finset.mem_univ _)
  have hp : y j ≠ 0 := by
    intro h
    apply hy
    funext i
    simpa [h] using hm i
  refine ⟨(y j)⁻¹ • y,j,inv_mul_cancel₀ hp,fun i => ?_,by rw [map_smul,he,smul_zero]⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hp),mul_one]
  exact hm i

theorem unit_window (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Channels, (∀ i, |z i| ≤ 1) → ∀ t : ℝ, |t| ≤ δ →
      possible r f c v T a b (physicalChannels (report r f c v T a b) + t • z) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (physical_interior f v hr hb)
  refine ⟨δ/2,half_pos hδ,fun z hz t ht => hd (lt_of_le_of_lt ?_ (half_lt_self hδ))⟩
  refine (dist_pi_le_iff (half_pos hδ).le).mpr fun i => ?_
  rw [Real.dist_eq,Pi.add_apply,add_sub_cancel_left,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hz i)).trans ht

theorem dimension_gap (hp : 0 < p) (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 ≤ ε → ∀ N w n (s : Survey (CappedView c p a b) n) R, n < 5 →
      globalRisk r f c v p T a b ε N w (fun y => surveyRun y s) R → δ ≤ R := by
  obtain ⟨δ,hδ,hd⟩ := unit_window f v hr hb
  refine ⟨δ,hδ,fun ε hε N w n s R hn hF => ?_⟩
  let y := cappedScan r f c p T a b
  let d := sampledView v hp hb 0 0
  let D := visited y d s
  let x := physicalChannels (report r f c v T a b)
  obtain ⟨z,j,hj,hz,he⟩ := unit_null c hn fun i => (D i).val.chamber
  let k := j.castLE (by decide : 5 ≤ 8)
  have h (t : ℝ) (ht : |t| ≤ δ) : |surveyRun y s k - (x j+t)| ≤ R := by
    obtain ⟨q,g,hq,hg⟩ := hd z hz t ht
    have hu : surveyRun y s = surveyRun (cappedScan q g c p T a b) s := by
      apply common_answers _ _ d
      intro i
      change cappedScan r f c p T a b (D i) = cappedScan q g c p T a b (D i)
      rw [cappedScan,cappedScan,scan_law f v hr hb,scan_law g v hq.admissible hb,hg,map_add,
        map_smul,show lensForm c (D i).val.chamber z = 0 from congrFun he i,smul_zero,add_zero]
    have hh : solveBook q g c v T a b N w k = x j+t := by
      unfold k
      rw [initial_five,hg,Pi.add_apply,Pi.smul_apply,hj,smul_eq_mul,mul_one]
    rw [hu,← hh]
    exact hF q g hq (cappedScan q g c p T a b) (fun _ => by simpa using hε) k
  have hp' := (abs_le.mp (h δ (abs_of_pos hδ).le)).1
  have hneg := (abs_le.mp (h (-δ) (by rw [abs_neg,abs_of_pos hδ]))).2
  linarith

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.unit_null
#print axioms Kasumi.Impact.Atlas.Cylinder.unit_window
#print axioms Kasumi.Impact.Atlas.Cylinder.dimension_gap
