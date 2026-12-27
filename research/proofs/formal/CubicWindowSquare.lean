import CubicWindowCorners

/-! A sign guard before squaring removes the radical without creating spurious acceptance. Any positive real width and any real error target are covered. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {a b c h s t u w D E : ℝ}

def shift {K : Type} [_root_.Field K] (D A : K) := A-1/8+D/2
def radicand {K : Type} [_root_.Field K] (D : K) := 4*(D/3)^3

theorem square_iff (hv : 0≤v) :
    v≤x ↔ 0≤x ∧ v^2≤x^2 := by
  constructor
  · exact fun he => ⟨hv.trans he,pow_le_pow_left₀ hv he 2⟩
  rintro ⟨hx,he⟩
  by_contra! hh
  exact not_le_of_gt (pow_lt_pow_left₀ hh hx (by decide : (2:ℕ)≠0)) he

theorem corner_square (hv : 0≤v) (he : v^2=D/3) :
    curve D (1/2-v)≤A ↔ 0≤shift D A ∧ radicand D≤(shift D A)^2 := by
  have hu : curve D (1/2-v) = 1/8-D/2+2*v^3 := by
    unfold curve
    linarith only [he,congrArg (fun z : ℝ => v*z) he]
  have hr : radicand D=(2*v^3)^2 := by rw [radicand,←he];ring
  rw [hu,hr,←square_iff (by positivity : 0≤2*v^3),shift]
  constructor <;> intro ht <;> linarith only [ht]

def Fits (D h A : ℝ) :=
  if 3/4≤D then 0≤A
  else if D≤3*(1/2-h)^2 then curve D h≤A
  else 0≤shift D A ∧ radicand D≤(shift D A)^2

theorem fits_iff (hh : 0≤h) (hh' : h≤1/2) : Fits D h A ↔ Envelope D h A := by
  unfold Fits
  split
  · exact (corner_zero (by assumption) hh hh').symm
  rename_i ha
  split
  · exact (corner_right (by unfold shoulder;assumption) hh hh').symm
  rename_i hb
  obtain ⟨hv,he,hu,hd⟩ := inside_root (lt_of_not_ge ha) (lt_of_not_ge hb)
  rw [corner_interior hu hh' hd,corner_square hv he]

def Passes (h A : ℝ) :=
  if h≤1/2 then Fits (choiceD h A) h A else 1/16≤A

theorem passes_iff (hh : 0<h) : Passes h A ↔ Offered 2 h A := by
  unfold Passes
  split
  · rename_i h₀
    rw [fits_iff hh.le h₀,short_iff hh h₀]
  rename_i h₀
  exact (long_iff (le_of_not_ge h₀)).symm

end Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.square_iff
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.corner_square
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.fits_iff
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.CubicWindow.passes_iff
