import FanAmplify
import BuriedRisk

/-! Sections carry the transverse area factor 1+t. A pressure scan deliberately divides out this factor and rescales effective pressure before taking powers. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord
open intervalIntegral
open Buried (Gauge Train testSum measured transform)
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α r : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

def sectionOf (t : ℝ) (ψ : Gauge) (w : Field) (l u : ℝ) :=
  ∫ v in l..u, span t * ψ (value D B z w t (r*v))

def interiorHalf (t : ℝ) (ψ : Gauge) :=
  sectionOf D B z r t ψ (middle h α r) 0 (core a p t) +
  sectionOf D B z r t ψ (inlet h α r) (core a p t) (meet a p t) +
  sectionOf D B z r t ψ (buffer a p α r) (meet a p t) (outer t)

def edgeHalf (t : ℝ) (ψ : Gauge) :=
  sectionOf D B z r t ψ (outerLayer r) (outer t) 2

def cell (t : ℝ) (ψ : Gauge) :=
  interiorHalf h D B z α 1 t ψ + interiorHalf h D B z α (-1) t ψ +
  (edgeHalf D B z 1 t ψ+edgeHalf D B z (-1) t ψ)

def read (T : Train a) (t : ℝ) (ψ : Gauge) :=
  measured T (fun _ h => cell h D B z α t ψ)

theorem left_chart (ψ : Gauge) (w : Field) (l u t : ℝ) :
    sectionOf D B z (-1) t ψ w l u =
      ∫ v in -u..-l, span t*ψ (value D B z w t v) := by
  simp only [sectionOf,neg_one_mul]
  exact integral_comp_neg (fun v => span t*ψ (value D B z w t v))

def energyStore (i : I) (t : ℝ) :=
  cell h D B z α t fun q => FrontHeat.U (g L hL i) (q i)
def internal (t : ℝ) := ∑ i, energyStore h D B z α L hL i t
def pressureGauge (t : ℝ) (i : I) (P : ℝ → ℝ) : Gauge :=
  fun q => thin t * P (span t*(q i).p)
def scan (T : Train a) (t : ℝ) (n : ℕ) := read D B z α T t (pressureGauge t 0 (·^n))
def readEnergy (i : I) (T : Train a) (t : ℝ) :=
  read D B z α T t (fun q => FrontHeat.U (g L hL i) (q i))

theorem symmetry (t : ℝ) (ψ : Gauge) :
    cell h D B z α t ψ = interiorHalf h D B z α (-1) t ψ+interiorHalf h D B z α 1 t ψ+
      (edgeHalf D B z (-1) t ψ+edgeHalf D B z 1 t ψ) := by
  unfold cell
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.left_chart
#print axioms Kasumi.Fan.symmetry
