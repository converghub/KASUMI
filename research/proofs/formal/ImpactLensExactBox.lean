import ImpactLensExactUpper
import ImpactLensExactImage

/-! Unequal, independent sensor bounds for all eight ledger entries. Every row margin is the exact image radius, including both signed numerical gains. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)

variable {t : Template} (h : legal t)
variable {r : Rig} (f : Profile) {c : Arc} (v : Vec)
variable {p T a b ε : ℝ} (hp : 0 < p) {N : ℕ} {w : ℕ → ℝ}

def source : Fin 8 → Fin 5 := ![0,1,2,3,4,1,1,1]

def weight (T : ℝ) (N : ℕ) (s : ℝ) : EightVector :=
  ![1,1,1,1,1,1,timeGain T N,solveGain T N s]

def margin (t : Template) (p T : ℝ) (N : ℕ) (s : ℝ) (d : Channels) (i : Fin 8) :=
  |weight T N s i| * radius (embed (geometry t)) p d (source i)

theorem row_form (t : Template) (p T : ℝ) (N : ℕ) (s : ℝ) (y : Channels) (i : Fin 8) :
    transfer t p T N s y i = weight T N s i * solution (embed (geometry t)) p y (source i) := by
  change liftHeat T N s (solution (embed (geometry t)) p y) i = _
  fin_cases i <;> simp [liftHeat,source,weight]

theorem margins (hp : 0 < p) (t : Template) (T : ℝ) (N : ℕ) (s : ℝ)
    {d y z : Channels} (hy : ∀ j, |y j-z j| ≤ d j) (i : Fin 8) :
    |transfer t p T N s y i-transfer t p T N s z i| ≤ margin t p T N s d i := by
  rw [row_form,row_form,←mul_sub,abs_mul,margin]
  exact mul_le_mul_of_nonneg_left (radius_bound _ hp hy _) (abs_nonneg _)

theorem margin_exact (hp : 0 < p) (t : Template) (T : ℝ) (N : ℕ) (s : ℝ)
    {d : Channels} (hd : 0 ≤ d) (i : Fin 8) :
    ∃ e : Channels, (∀ j, |e j| = d j) ∧
      |transfer t p T N s e i| = margin t p T N s d i := by
  let m := embed (geometry t)
  refine ⟨signs m p d (source i),saturated m hd p _,?_⟩
  rw [row_form,abs_mul,radius_exact,margin,abs_of_nonneg (show 0 ≤ radius m p d (source i) from
    div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hd j)) hp.le)]

theorem physical_box (hD : r.D = 0) (hb : Band c a b) (hT : 0 < T)
    (ht : T ≤ r.d.ν/r.d.k) (hn : 0 < N) (hw : Relax.Admissible 1 w N)
    {d y : Channels} (hy : ∀ j, |y j-readings h hp r f c v T a b j| ≤ d j) (i : Fin 8) :
    |recover t p T N (w N) y i-solveBook r f c v T a b N w i| ≤ margin t p T N (w N) d i := by
  rw [←exact_eight h f v hp hD hb hT ht hn hw]
  exact margins hp t T N (w N) hy i

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.row_form
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.margins
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.margin_exact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.physical_box
