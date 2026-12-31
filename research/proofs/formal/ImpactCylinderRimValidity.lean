import ImpactCylinderRimConfidence

/-! Exact validity of a noisy data box. The check succeeds uniformly for
small enough errors at every interior physical state. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

def cube (s : Quartet) (ε : ℝ) (x : Quartet) :=
  ∀ i, |s i - encode x i| ≤ ε

variable {r c v} {d : Arc} {T h L ε : ℝ} {s x : Quartet}

theorem endpoint_adjust (s : Quartet) (δ : ℝ) :
    endpoint s δ = adjust (demix s) 3 δ := by
  funext i
  fin_cases i <;> simp [endpoint,adjust,Pi.single_apply]

theorem interior_iff (hh : 0 < h) (hε : 0 ≤ ε) :
    InteriorData d T h L ε s ↔ ∀ x, cube s ε x → AdmissibleData d T h L x := by
  constructor
  · intro hs z hz
    have he := gain_diamond (s - encode z) hz
    rw [demix_sub,demix_encode] at he
    exact diamond_inside hh hs he
  intro hs
  have he (j : Four) (t : ℝ) (ht : |t| ≤ ε) :=
    hs (adjust (demix s) j t) (fun i => (adjust_signal _ _ _ _).trans_le ht)
  refine ⟨?_,?_,?_⟩
  · rw [endpoint_adjust]
    exact he _ _ (abs_of_nonneg hε).le
  · rw [endpoint_adjust]
    exact he _ _ (by rw [abs_neg,abs_of_nonneg hε])
  simpa [adjust] using (he 2 ε (abs_of_nonneg hε).le).headroom

theorem interior_realizable (hh : 0 < h) (hT : 0 < T) (hε : 0 ≤ ε) :
    InteriorData d T h L ε s ↔
      ∀ x, cube s ε x → ∃ g w, Aperture g d h L ∧ packet g w T h = x := by
  rw [interior_iff hh hε]
  constructor
  · exact fun ha z hz => aperture_of_data hh hT (ha z hz)
  intro ha z hz
  obtain ⟨g,w,hg,rfl⟩ := ha z hz
  exact data_of_aperture w hh hT hg

theorem observed_cube (hh : 0 < h) (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k)
    (hc : Aperture c d h L) :
    fitsReadings r f c d v T h ε s ↔ cube s ε (packet c v T h) := by
  have he : meter r f c d v T h ∘ bipolar = encode (packet c v T h) := by
    rw [meter_eq f v hh (by linarith [hc.lower]) hc.upper.le hT ht,bipolar_rows]
  rw [cube,← he]
  rfl

theorem demix_distance (hε : 0 ≤ ε) (hx : cube s ε x) : dist (demix s) x ≤ ε := by
  have he : sq4 (demix s - x) ≤ ε^2 := by
    have hq (i : Four) : ((s - encode x) i)^2 ≤ ε^2 :=
      sq_le_sq.mpr ((hx i).trans (le_abs_self _))
    have hw := demix_parseval (s - encode x)
    rw [demix_sub,demix_encode] at hw
    rw [hw,sq4,Fin.sum_univ_four]
    linarith [hq 0,hq 1,hq 2,hq 3]
  refine (dist_pi_le_iff hε).mpr fun i => ?_
  rw [Real.dist_eq]
  exact (sq_le_sq.mp ((component _ i).trans he)).trans (abs_of_nonneg hε).le

theorem valid_near (hh : 0 < h) (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k)
    (hc : Aperture c d h L) (v : Vec) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 ≤ ε → ε < δ → ∀ s,
      fitsReadings r f c d v T h ε s → InteriorData d T h L ε s := by
  obtain ⟨η,hη,he⟩ := Metric.eventually_nhds_iff.mp (near_data (data_of_aperture v hh hT hc))
  refine ⟨η/2,half_pos hη,fun e he₀ hδ y hy => (interior_iff hh he₀).mpr fun z hz => he ?_⟩
  have h₁ := demix_distance he₀ ((observed_cube f hh hT ht hc).mp hy)
  have h₂ := demix_distance he₀ hz
  rw [dist_comm] at h₂
  exact (dist_triangle z (demix y) _).trans_lt ((add_le_add h₂ h₁).trans_lt (by linarith))

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.endpoint_adjust
#print axioms Kasumi.Impact.Atlas.Cylinder.interior_iff
#print axioms Kasumi.Impact.Atlas.Cylinder.interior_realizable
#print axioms Kasumi.Impact.Atlas.Cylinder.observed_cube
#print axioms Kasumi.Impact.Atlas.Cylinder.demix_distance
#print axioms Kasumi.Impact.Atlas.Cylinder.valid_near
