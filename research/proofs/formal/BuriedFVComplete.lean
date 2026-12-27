import BuriedFVRatPrior
import BuriedFVContinuous

/-! End-to-end finite volume calculation from the original integrals to certified signed errors. -/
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

def startRow (a : Range) (D α : ℝ) := row a D α (seed a) (spread a)
def continuousRow (a : Range) (D α : ℝ) := solution a D α (seed a) (spread a)
def discreteRow (a : Range) (D α : ℝ) (m : Method) (H : List ℝ) :=
  finalRow a m D α (seed a) (spread a) H

def increase (T : Train a) (q r : Cell) :=
  volumeOf T*(heatContent L hL r - heatContent L hL q)

theorem initial_iff (hn : 0 < T.points.length) (q : Cell) :
    ConservesAverage (volumeOf T) (Buried.read D b y α T 0) q L hL ↔ q=startRow a D α (b y) := by
  rw [projected_iff D α L hL b y T ⟨le_rfl,(window_pos a).le⟩ hn,shadow_zero]
  rfl

theorem continuous_gain (ht : 0 ≤ t) :
    Balances a L hL (start a D B α) (continuousRow a D α t B) (changeExact a t) :=
  conservative D B α L hL (exact_move (initial a) ht)

structure Calculation (D α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (b : ℝ → ℝ)
    (T : Train a) (H : List ℝ) : Prop where
  projection : ∀ y (t : ℝ), t ∈ Set.Icc 0 (window a) → ∀ q,
    ConservesAverage (volumeOf T) (Buried.read D b y α T t) q L hL ↔
      q=shadow a D (b y) α t
  init : continuousRow a D α 0=startRow a D α
  evolution : ∀ t : ℝ, 0 ≤ t → Evolution D L hL (continuousRow a D α) t
  unique : ∀ Q : ℝ → Row, ∀ t : ℝ, 0 ≤ t → Q 0=startRow a D α →
    (∀ s ∈ Set.Icc 0 t, Evolution D L hL Q s) → Q t=continuousRow a D α t
  exact : ∀ B, Balances a L hL (start a D B α) (continuousRow a D α H.sum B)
    (changeExact a H.sum)
  path : ∀ m Q, Path D L hL m H (startRow a D α) Q ↔ Q=discreteRow a D α m H
  balance : ∀ m B, Balances a L hL (start a D B α) (discreteRow a D α m H B)
    (changeU a m H)
  ledger : ∀ y,
    increase L hL T (start a D (b y) α) (discreteRow a D α predictor H (b y)) -
      readWork D b y α L hL T H.sum =
      readShock D b y α L hL T H.sum + readDrag D b y α T H.sum +
      trainSpace T H + T.points.length*timeError a H + T.points.length*iterError a H
  signs : 0 < H.sum → ∀ p, Admits a p → HeatOrder a H ∧ ErrorOrder a p H
  prior : ∀ y (η : ℝ), 0 < η → Within (floorRisk a T.points.length H.sum+η/2)
    (exactTerms D α L hL b y T H) (BuriedFV.prior (degree a T.points.length η) a T.points.length H)

theorem complete (hn : 0 < T.points.length) (w : Schedule a H) :
    Calculation D α L hL b T H := by
  have hp (m : Method) : Path D L hL m H (startRow a D α) (discreteRow a D α m H) :=
    (path_iff D α L hL (initial a) (accepts m w)).mpr rfl
  refine ⟨fun y _ ht => projected_iff D α L hL b y T ht hn,exact_zero D α _ _ _,
    fun _ ht => exact_evolution D α L hL (initial a) ht,
    fun _ _ ht hq he => continuous_unique D α L hL (initial a) ht hq he,
    fun B => continuous_gain D B α L hL (allowed_time w).1,
    fun m _ => path_iff D α L hL (initial a) (accepts m w),
    fun m B => path_gain D B α L hL (accepts m w) (hp m),?_,
    fun ht _ u => ⟨strict_heat w ht,error_signs u w ht⟩,
    fun y _ hη => near_optimal D α L hL b y T w hη⟩
  intro y
  rw [increase,train_balance D (b y) α L hL T w (hp predictor)]
  exact train_ledger D α L hL b y T w

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.initial_iff
#print axioms Kasumi.BuriedFV.continuous_gain
#print axioms Kasumi.BuriedFV.complete
