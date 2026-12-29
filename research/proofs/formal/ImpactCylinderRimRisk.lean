import ImpactCylinderRimCollision

/-! Exact Euclidean minimax error for the four linear packet coordinates.
The lower bound even gives the estimator all shifts and both chambers. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

def readings4 (s : Query → ℝ) := demix (s ∘ bipolar)

def risk (r : Rig) (f : Profile) (c d : Arc) (T h ε : ℝ)
    (F : (Query → ℝ) → Quartet) (R : ℝ) :=
  0 ≤ R ∧ ∀ (w : Vec) (s : Query → ℝ),
    (∀ q, |s q - meter r f c d w T h q| ≤ ε) →
      sq4 (F s - packet c w T h) ≤ R^2

variable {r c} {d : Arc} {T h ε : ℝ}

theorem packet_noise (hh : 0 < h) (hs : h ≤ c.R/2) (hd : c.R ≤ d.R)
    (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) {s : Quartet}
    (he : ∀ i, |s i - meter r f c d v T h (bipolar i)| ≤ ε) :
    sq4 (demix s - packet c v T h) ≤ ε^2 := by
  rw [← exact_packet f v hh hs hd hT ht,← demix_sub,demix_parseval]
  have hq (i : Four) :
      ((s - meter r f c d v T h ∘ bipolar) i)^2 ≤ ε^2 :=
    sq_le_sq.mpr ((he i).trans (le_abs_self _))
  unfold sq4
  rw [Fin.sum_univ_four]
  linarith [hq 0,hq 1,hq 2,hq 3]

theorem component (x : Quartet) (i : Four) : (x i)^2 ≤ sq4 x :=
  Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem packet_minimax (hh : 0 < h) (hs : h ≤ c.R/2) (hd : c.R ≤ d.R)
    (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) (hε : 0 ≤ ε) :
    risk r f c d T h ε readings4 ε ∧
      ∀ F R, risk r f c d T h ε F R → ε ≤ R := by
  refine ⟨⟨hε,fun w s hq => packet_noise f w hh hs hd hT ht (s:=s ∘ bipolar)
    (fun i => hq (bipolar i))⟩,?_⟩
  intro F R hR
  let obs := meter r f c d 0 T h
  have ha := (aperture_gains hh hs hT).1.trans (aperture_gains hh hs hT).2
  have bound (t : ℝ) (hh' : |t| ≤ ε) : |F obs 0 - t| ≤ R := by
    let u : Vec := ![0,t / direct c T h,0]
    have he (q : Query) : |obs q - meter r f c d u T h q| ≤ ε := by
      have hz : obs q - meter r f c d u T h q = -t := by
        unfold obs
        rw [meter_eq f _ hh hs hd hT ht,meter_eq f _ hh hs hd hT ht]
        simp [readPacket,packet,u,mul_div_cancel₀ _ ha.ne']
      rwa [hz,abs_neg]
    have hc := (component _ 0).trans (hR.2 u obs he)
    have hu := (sq_le_sq.mp hc).trans (abs_of_nonneg hR.1).le
    simpa [packet,u,mul_div_cancel₀ _ ha.ne'] using hu
  exact (le_abs_self _).trans (centered_scalar (bound ε (abs_of_nonneg hε).le)
    (bound (-ε) (by rw [abs_neg,abs_of_nonneg hε])))

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.packet_noise
#print axioms Kasumi.Impact.Atlas.Cylinder.component
#print axioms Kasumi.Impact.Atlas.Cylinder.packet_minimax
