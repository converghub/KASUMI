import BuriedBundle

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

def read (ψ : Gauge) := measured T (fun _ h => cell h D b y α t ψ)
def readShock := measured T (fun _ h => shock h D b y α L hL t)
def readDrag := measured T (fun _ h => drag h D b y α t)
def readWork := measured T (fun _ h => rev h D b y α L hL t)
def readEnergy := measured T (fun _ h => energyStore h D b y α L hL i t)

theorem same_cells {S : Train a} (hs : S.points.length = T.points.length) (ψ : Gauge)
    (he : ∀ {p q} (u : Admits a p) (v : Admits a q),
      cell u D b y α t ψ = cell v D b y α t ψ) :
    read D b y α S t ψ = read D b y α T t ψ := by
  let u : Admits a a.lo := ⟨le_rfl,a.valid⟩
  let F : ∀ p, Admits a p → ℝ := fun _ h => cell h D b y α t ψ
  have hf (R : Train a) : measured R F = R.points.length*cell u D b y α t ψ := by
    rw [transform R F (fun _ => cell u D b y α t ψ) (fun _ v => he v u),test_constant]
  change measured S F = measured T F
  rw [hf,hf,hs]

theorem moment (m : ℕ) :
    read D b y α T t (pressureGauge i (·^m)) =
      4*j i^m*T.points.length + (2*j i^m*lag a t)*testSum T.points (pressurePoly m) := by
  have hf (p : ℝ) (h : Admits a p) :
      cell h D b y α t (pressureGauge i (·^m)) =
        4*j i^m + (2*j i^m*lag a t)*pressurePoly m p := by
    rw [pressure_read,mul_pow]
    apply mul_left_cancel₀ (sub_pos.mpr (strong h)).ne'
    linear_combination 2*j i^m*(p^m-1)*(inside h t).2 -
      2*j i^m*lag a t*pressure_identity m p
  rw [read,transform _ _ _ hf,test_add,test_constant,test_scale]
  ring

theorem moment_equal (m : ℕ) (hm : m ≤ n) :
    read D b y α (train k false) t (pressureGauge i (·^m)) =
      read D b y α (train k true) t (pressureGauge i (·^m)) := by
  rw [moment,moment]
  simp only [train,count,discard d n (pressurePoly m) x (low_enlarge (low_pressure d m) hm)]

theorem energy_same (hn : 1 ≤ n) :
    readEnergy D b y α L hL i (train k false) t =
    readEnergy D b y α L hL i (train k true) t := by
  refine indistinguishable k _ (fun z => 2*j i*lag a t*z+
    (4*(j i+L i)+6*j i*lag a t)) ?_ (low_enlarge (low_affine d _ _) hn)
  intro p h
  rw [stored]
  ring

end Kasumi.Buried
#print axioms Kasumi.Buried.same_cells
#print axioms Kasumi.Buried.moment
#print axioms Kasumi.Buried.moment_equal
#print axioms Kasumi.Buried.energy_same
