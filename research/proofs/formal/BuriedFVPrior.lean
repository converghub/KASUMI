import BuriedFVPhysical
import BuriedFVCoordinates

/-! A second estimator requiring no additional pressure gauges. The given pressure range and N suffice. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

variable (b : ℝ → ℝ) (y : ℝ) (T : Train a)

def avgEnds (a : Range) (f : ℝ → ℝ → ℝ) (t : ℝ) := (f a.lo t+f a.hi t)/2
def radEnds (a : Range) (f : ℝ → ℝ → ℝ) (t : ℝ) := (f a.hi t-f a.lo t)/2

def prior (n : ℕ) (a : Range) (N : ℕ) (H : List ℝ) : Components where
  compression := N*avgEnds a workHeat H.sum
  shock := N*avgEnds a shockHeat H.sum
  friction := N*(16*H.sum)
  space := N*(center n a H-avgEnds a actual H.sum)
  time := N*(changeU a implicitStep H - center n a H)
  iterate := N*iterError a H

theorem exact_prior_closure (n : ℕ) (a : Range) (N : ℕ) (H : List ℝ) :
    closeSum (prior n a N H) = N*changeU a predictor H := by
  simp only [closeSum,prior,avgEnds,workHeat,shockHeat,actual,iterError]
  ring

theorem rad_sum (a : Range) (t : ℝ) :
    radEnds a shockHeat t+radEnds a workHeat t =
      radEnds a actual t ∧ radEnds a actual t=2*t*(a.hi-a.lo) := by
  unfold radEnds shockHeat workHeat actual
  constructor <;> ring

theorem sum_prior {f : ℝ → ℝ → ℝ}
    (he : ∀ p, Admits a p → f p t ∈ Icc (f a.lo t) (f a.hi t)) :
    |testSum T.points (fun p => f p t)-T.points.length*avgEnds a f t| ≤
      T.points.length*radEnds a f t := by
  have lo : testSum T.points (fun _ => f a.lo t) ≤ testSum T.points (fun p => f p t) :=
    List.sum_le_sum (fun p hp => (he p (T.valid p hp)).1)
  have hi : testSum T.points (fun p => f p t) ≤ testSum T.points (fun _ => f a.hi t) :=
    List.sum_le_sum (fun p hp => (he p (T.valid p hp)).2)
  rw [test_constant] at lo hi
  unfold avgEnds radEnds
  exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩

theorem gross_as_sum (t : ℝ) : gross T t = testSum T.points (fun p => actual p t) := by
  rw [gross,←test_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  unfold actual
  ring

variable (ht : t ∈ Icc 0 (window a))
include ht
theorem physical_prior :
    |gross T t-T.points.length*avgEnds a actual t| ≤ T.points.length*radEnds a actual t ∧
    |readShock D b y α L hL T t-T.points.length*avgEnds a shockHeat t| ≤
      T.points.length*radEnds a shockHeat t ∧
    |readWork D b y α L hL T t-T.points.length*avgEnds a workHeat t| ≤
      T.points.length*radEnds a workHeat t := by
  rw [gross_as_sum,readShock,readWork,
    transform _ _ (fun p => shockHeat p t) (fun _ h => shock_total h ht D b y α L hL),
    transform _ _ (fun p => workHeat p t) (fun _ h => rev_total h ht D b y α L hL)]
  exact ⟨sum_prior T (fun _ h => (prior_bounds h ht.1).1),
    sum_prior T (fun _ h => (prior_bounds h ht.1).2.1),
    sum_prior T (fun _ h => (prior_bounds h ht.1).2.2)⟩

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.exact_prior_closure
#print axioms Kasumi.BuriedFV.rad_sum
#print axioms Kasumi.BuriedFV.sum_prior
#print axioms Kasumi.BuriedFV.gross_as_sum
#print axioms Kasumi.BuriedFV.physical_prior
