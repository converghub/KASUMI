import ImpactCylinderRimRisk

/-! Two-coordinate projections of the deterministic error set. In
particular the gain diamond is exact when both drifts are unknown. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

variable {r c} {d : Arc} {T h ε : ℝ} {s : Quartet}

theorem encode_demix (x : Quartet) : encode (demix x) = x := by
  funext i
  fin_cases i <;> simp [demix,encode,hadamard,Fin.sum_univ_four] <;> ring

theorem gain_diamond (x : Quartet) (hx : ∀ i, |x i| ≤ ε) :
    |demix x 2| + |demix x 3| ≤ ε := by
  rw [← scalar_diamond]
  simp [demix,encode,hadamard,Fin.sum_univ_four,abs_le]
  all_goals repeat' constructor
  all_goals linarith [abs_le.mp (hx 0),abs_le.mp (hx 1),abs_le.mp (hx 2),abs_le.mp (hx 3)]

theorem transverse_diamonds (x : Quartet) (hx : ∀ i, |x i| ≤ ε) :
    |demix x 0| + |demix x 2| ≤ ε ∧ |demix x 1| + |demix x 3| ≤ ε := by
  rw [← scalar_diamond,← scalar_diamond]
  simp [demix,encode,hadamard,Fin.sum_univ_four,abs_le]
  all_goals repeat' constructor
  all_goals linarith [abs_le.mp (hx 0),abs_le.mp (hx 1),abs_le.mp (hx 2),abs_le.mp (hx 3)]

def fitsReadings (r : Rig) (f : Profile) (c d : Arc) (v : Vec) (T h ε : ℝ) (s : Quartet) :=
  ∀ i, |s i - meter r f c d v T h (bipolar i)| ≤ ε

theorem projected (hh : 0 < h) (hs : h ≤ c.R/2) (hd : c.R ≤ d.R)
    (hT : 0 < T) (ht : T ≤ r.d.ν/r.d.k) :
    (∃ w, fitsReadings r f c d w T h ε s) ↔
      |demix s 2 - direct c T h| + |demix s 3 - curved c T h| ≤ ε := by
  constructor
  · rintro ⟨u,hu⟩
    have he := gain_diamond (s - meter r f c d u T h ∘ bipolar) hu
    rw [demix_sub,exact_packet f u hh hs hd hT ht] at he
    exact he
  intro hq
  let w : Vec := ![0,demix s 0/direct c T h,demix s 1/curved c T h]
  have hb := aperture_gains hh hs hT
  have ha := hb.1.trans hb.2
  obtain ⟨h₁,h₂⟩ := (scalar_diamond _ _ _).mpr hq
  have h₃ := abs_le.mp h₁
  have h₄ := abs_le.mp h₂
  refine ⟨w,fun i => ?_⟩
  change |s i - (meter r f c d w T h ∘ bipolar) i| ≤ ε
  rw [meter_eq f w hh hs hd hT ht,bipolar_rows]
  have he (j : Four) : encode (demix s) j = s j := congrFun (encode_demix s) j
  rw [← he i]
  fin_cases i <;>
    simp [encode,hadamard,Fin.sum_univ_four,packet,w,mul_div_cancel₀ _ ha.ne',
      mul_div_cancel₀ _ hb.1.ne',abs_le] <;>
    constructor <;> linarith

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.encode_demix
#print axioms Kasumi.Impact.Atlas.Cylinder.gain_diamond
#print axioms Kasumi.Impact.Atlas.Cylinder.transverse_diamonds
#print axioms Kasumi.Impact.Atlas.Cylinder.projected
