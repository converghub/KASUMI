import CubicWindowCurve

/-! The central interval gives the largest possible shape parameter. Testing the half-length boundary interval then forces a uniform shape lower bound. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

def Envelope (D h A : ℝ) := ∀ s∈Icc (0:ℝ) h, curve D s≤A

theorem boundary_forced (hp : Lobe.admissible 2 p) (hb : Budget p 1 h A)
    (hh : h≤1) : Envelope (shape p) h A := by
  intro s hs
  have ht := hs.2.trans hh
  have he := (abs_le.mp (hb 0 s le_rfl hs.1 ht (by simpa using hs.2))).2
  have hu := (abs_le.mp (hb (1-s) 1 (sub_nonneg.mpr ht) (sub_le_self _ hs.1)
    le_rfl (by simpa using hs.2))).2
  linarith only [he,hu,endpoint_pair hp s]

theorem center_forced (hp : Lobe.admissible 2 p) (hb : Budget p 1 h A)
    (hh : 0≤h) (hh' : h≤1) : descent (shape p) h≤A := by
  have hu := (abs_le.mp (hb ((1-h)/2) ((1+h)/2) (by linarith only [hh'])
    (by linarith only [hh]) (by linarith only [hh']) (by linarith))).1
  linarith only [hu,center_pair hp h]

theorem shape_forced (hp : Lobe.admissible 2 p) (hb : Budget p 1 h A)
    (hh : 0<h) (hh' : h≤1) : shape p≤choiceD h A := by
  have hu := center_forced hp hb hh.le hh'
  rw [descent] at hu
  exact sub_le_iff_le_add.mp ((le_div_iff₀' hh).mpr hu)

theorem envelope_forced (ha : Offered 2 h A) (hh : 0<h) (hh' : h≤1) :
    Envelope (choiceD h A) h A := by
  obtain ⟨p,hp,hb⟩ := ha
  exact fun _ hs => (curve_anti (shape_forced hp hb hh hh') hs.1).trans
    (boundary_forced hp hb hh' _ hs)

theorem middle_floor (hh : 0<h) (he : Envelope D h (descent D h)) :
    3/16+(h-1/2)^2/4≤D := by
  have hu := he (h/2) ⟨by positivity,half_le_self hh.le⟩
  apply le_of_mul_le_mul_left _ hh
  unfold curve descent at hu
  linarith only [hu]

theorem envelope_floor (hh : 0<h) (he : Envelope (choiceD h A) h A) :
    3/16≤choiceD h A := by
  have hu := middle_floor (D:=choiceD h A) hh (by rw [descent_choice hh];exact he)
  linarith only [hu,sq_nonneg (h-1/2)]

theorem hard_floor (ha : Offered 2 h A) (hh : 0<h) (hh' : h≤1) : h*(1-h)/4≤A := by
  have hu := envelope_forced ha hh hh'
  have hv := middle_floor (D:=choiceD h A) hh (by rw [descent_choice hh];exact hu)
  rw [choiceD] at hv
  linarith only [mul_le_mul_of_nonneg_left hv hh.le,mul_div_cancel₀ A hh.ne']

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.boundary_forced
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.center_forced
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.shape_forced
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.envelope_forced
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.middle_floor
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.envelope_floor
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.hard_floor
