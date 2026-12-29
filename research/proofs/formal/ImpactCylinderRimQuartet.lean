import ImpactCylinderRimShell
import ImpactCylinderRimHadamard

/-! Two chambers in two frames give a four-component Hadamard transform.
Aperture h, duration T and an enclosing shell d are fixed across all runs. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

abbrev Quartet := Four → ℝ
abbrev Query := Bool × Vec

def direct (c : Arc) (T h : ℝ) := 4*T*Rim.gap c*h
def curved (c : Arc) (T h : ℝ) := 4*T*Rim.gap c*(c.R-root c h)
def packet (c : Arc) (v : Vec) (T h : ℝ) : Quartet :=
  ![direct c T h * v 1,curved c T h * v 2,direct c T h,curved c T h]

def meter (r : Rig) (f : Profile) (c d : Arc) (v : Vec) (T h : ℝ) (q : Query) :=
  if q.1 then shellFlux r f c d (v + q.2) T (-h) 0
  else shellFlux r f c d (v + q.2) T 0 h

def readPacket (x : Quartet) (q : Query) :=
  x 0 + x 2 * q.2 1 + (if q.1 then 1 else -1) * (x 1 + x 3 * q.2 2)

def bipolar : Four → Query :=
  ![(true,![0,1,1]),(true,![0,-1,-1]),(false,![0,1,1]),(false,![0,-1,-1])]

def encode (x : Quartet) : Quartet := fun j => ∑ k, hadamard j k * x k
def demix (x : Quartet) : Quartet := fun j => encode x j / 4
def sq4 (x : Quartet) := ∑ i, (x i)^2

theorem bipolar_rows (x : Quartet) : readPacket x ∘ bipolar = encode x := by
  funext i
  fin_cases i <;> simp [readPacket,bipolar,encode,hadamard,Fin.sum_univ_four] <;> ring

theorem demix_encode (x : Quartet) : demix (encode x) = x := by
  funext i
  fin_cases i <;> simp [demix,encode,hadamard,Fin.sum_univ_four] <;> ring

theorem demix_sub (x y : Quartet) : demix (x-y) = demix x - demix y := by
  funext i
  simp only [demix,encode,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,sub_div]

theorem demix_parseval (x : Quartet) : sq4 (demix x) = sq4 x / 4 := by
  simp [demix,sq4,encode,Fin.sum_univ_four,hadamard]
  ring

variable {r c} {T h : ℝ} {d : Arc}

theorem aperture_gains (hh : 0 < h) (hs : h ≤ c.R/2) (hT : 0 < T) :
    0 < curved c T h ∧ curved c T h < direct c T h := by
  have hx := Real.sq_sqrt (root_square c (show |h| ≤ c.R/2 by rwa [abs_of_pos hh])).le
  have hy := Real.sqrt_nonneg (c.R^2 - h^2)
  have hk : c.R - root c h < h := by
    unfold root
    by_contra! hn
    have he : Real.sqrt (c.R^2-h^2) ≤ c.R - h := by linarith
    nlinarith [sq_le_sq₀ hy (by linarith : 0 ≤ c.R-h) |>.mpr he,sq_pos_of_pos hh]
  have hp : 0 < 4*T*Rim.gap c := mul_pos (by positivity) (Rim.gap_pos c)
  exact ⟨mul_pos hp (sub_pos.mpr (root_strict c hh.ne')),mul_lt_mul_of_pos_left hk hp⟩

theorem meter_eq (hh : 0 < h) (hs : h ≤ c.R/2) (hd : c.R ≤ d.R) (hT : 0 < T)
    (ht : T ≤ r.d.ν / r.d.k) :
    meter r f c d v T h = readPacket (packet c v T h) := by
  have hl : Band c (-h) 0 := ⟨neg_le_neg hs,hh.le.trans hs,neg_lt_zero.mpr hh⟩
  have hr : Band c 0 h := ⟨neg_nonpos.mpr (hh.le.trans hs),hs,hh⟩
  funext q
  simp only [meter,readPacket,packet,shell_formula f _ hl hd hT ht,shell_formula f _ hr hd hT ht,
    Pi.add_apply,root_even,root_center]
  split <;> simp [direct,curved] <;> ring

theorem exact_packet (hh : 0 < h) (hs : h ≤ c.R/2) (hd : c.R ≤ d.R) (hT : 0 < T)
    (ht : T ≤ r.d.ν / r.d.k) :
    demix (meter r f c d v T h ∘ bipolar) = packet c v T h := by
  rw [meter_eq f v hh hs hd hT ht,bipolar_rows,demix_encode]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.bipolar_rows
#print axioms Kasumi.Impact.Atlas.Cylinder.demix_encode
#print axioms Kasumi.Impact.Atlas.Cylinder.demix_sub
#print axioms Kasumi.Impact.Atlas.Cylinder.demix_parseval
#print axioms Kasumi.Impact.Atlas.Cylinder.aperture_gains
#print axioms Kasumi.Impact.Atlas.Cylinder.meter_eq
#print axioms Kasumi.Impact.Atlas.Cylinder.exact_packet
