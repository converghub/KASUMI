import BuriedGap

/-! The two marginal velocity laws are tested independently. Joint moments are deliberately not included. -/
noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {d x : ℝ} {n : ℕ}
variable (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (i : I) (T : Train a) (t : ℝ) (k : Fits a d n x)

abbrev SensorFunction := {f : ℝ → ℝ // Continuous f}

structure History (a : Range) (n : ℕ) where
  tiles : ℕ
  mass : ℝ → I → ℝ
  momentum : ℝ → I → V → ℝ
  total : ℝ → I → ℝ
  internal : ℝ → I → ℝ
  powers : ℝ → I → Fin (n+1) → ℝ
  normal : ℝ → I → SensorFunction → ℝ
  shear : ℝ → I → SensorFunction → ℝ

def history (n : ℕ) : History a n where
  tiles := T.points.length
  mass := fun t i => read D b y α T t fun q => (q i).ρ
  momentum := fun t i z => read D b y α T t fun q => (q i).ρ*(q i).v z
  total := fun t i => read D b y α T t fun q => FrontHeat.E (g L hL i) (q i)
  internal := fun t i => readEnergy D b y α L hL i T t
  powers := fun t i m => read D b y α T t (pressureGauge i (·^(m:ℕ)))
  normal := fun t i F => read D b y α T t fun q => F.val ((q i).v 0)*(q i).ρ
  shear := fun t i F => read D b y α T t fun q => F.val ((q i).v 1)*(q i).ρ

theorem normal_same (F : ℝ → ℝ) (hn : 1 ≤ n) :
    read D b y α (train k false) t (fun q => F ((q i).v 0)*(q i).ρ) =
    read D b y α (train k true) t (fun q => F ((q i).v 0)*(q i).ρ) := by
  let Z : ℝ → ℝ := fun _ => 0
  let B := base D b y α i Z F Z a t
  let u := 2*lag a t*j i*curvature F D
  refine indistinguishable k _ (fun z => -u*z+(B+u)) ?_ (low_enlarge (low_affine d _ _) hn)
  intro p h
  have hs : reads (fun q => F ((q i).v 0)*(q i).ρ) i Z F Z := by
    intro Q _
    simp [sensor,Z]
  rw [convert_cell h D b y α i Z F Z t _ hs,observe h D b y α i Z F Z continuous_const]
  unfold B u Z
  ring

theorem same_history (hn : 1 ≤ n) :
    history D b y α L hL (train k false) n =
      history D b y α L hL (train k true) n := by
  have hh := twin_lengths k
  unfold history
  congr 1
  · funext t i
    exact same_cells D b y α _ t hh _ fun u v => mass_equal u D b y α i v t
  · funext t i z
    exact same_cells D b y α _ t hh _ fun u v => momentum_equal u D b y α i v t z
  · funext t i
    exact same_cells D b y α _ t hh _ fun u v => energy_equal u D b y α L hL i v t
  · funext t i
    exact energy_same D b y α L hL i t k hn
  · funext t i m
    exact moment_equal D b y α i t k m (Nat.le_of_lt_succ m.isLt)
  · funext t i F
    exact normal_same D b y α i t k F.val hn
  funext t i F
  exact same_cells D b y α _ t hh _ fun u v => transverse_statistics u D b y α i F.val
    F.property v t

end Kasumi.Buried
#print axioms Kasumi.Buried.normal_same
#print axioms Kasumi.Buried.same_history
