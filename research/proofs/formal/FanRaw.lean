import FanJoint
import PressureScanTotal

/-! Sharp conditional max-norm radius using a single pressure snapshot. The power sums required by the sensor are those of the rescaled effective pressure, with a bounded error only in the last entry. -/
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

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

variable {x y δ c d : ℝ} {n : ℕ}

variable {H : List ℝ} {q r : Cell}

variable (T : Train a) (σ : Policy)

open BuriedFV (Components Within closeSum)
variable {N n : ℕ} {K ε u : ℝ} (hs : Schedule a 0 H)

variable {R : ℕ → ℝ} {l v : ℝ}

def fits (N : ℕ) (u ε : ℝ) (R : ℕ → ℝ) :=
  T.points.length=N ∧ (∀ k<N, R k=scan D B z α T u k) ∧ |scan D B z α T u N-R N| ≤ ε

theorem raw_iff (hu : 0 ≤ u) :
    fits D B z α T N u ε R ↔
      Buried.Hermite.FitsScan D (fun _ => z) 0 α T N u ε R := by
  simp only [fits,Buried.Hermite.FitsScan,Buried.Hermite.Agrees,
    fun k => scan_same D B z α T k hu]

variable (hN : 2 ≤ N) (hu : 0 ≤ u)
include hN hu
theorem raw_first (ht : fits D B z α T N u ε R) :
    Buried.decode a u R 1 = Buried.powers T.points 1 :=
  (Buried.Hermite.scan_iff D (fun _ => z) 0 α hu).mp
    ((raw_iff D B z α T hu).mp ht).2.1 1 (by omega)

include hs
theorem raw_value (ht : fits D B z α T N u ε R) (Q : ℝ) :
    Within K (actual D B z α L hL T σ H)
      (complete a α L σ H N (Buried.decode a u R 1) Q) ↔
      |Buried.readShock D (fun _ => z) 0 α L hL T H.sum-Q| ≤ K := by
  rw [raw_first D B z α T hN hu ht,←ht.1,transfer D B z α L hL T σ hs,
    shock_link _ _ _ _ _ _ _ _ (end_time hs)]

theorem conditional_joint (h₀ : R 0=4*N) (h : Buried.Hermite.Limits a N u ε R l v) :
    (∃ E, ∀ T : Train a, fits D B z α T N u ε R →
      Within K (actual D B z α L hL T σ H) E) ↔
    (Buried.Hermite.heat a N u H.sum R l-Buried.Hermite.heat a N u H.sum R v)/2 ≤ K := by
  have hc := fun x => Buried.Hermite.conditional D (fun _ => z) 0 α hu h₀ L hL (end_time hs)
    hN h x K
  constructor
  · rintro ⟨E,hE⟩
    apply (le_add_of_nonneg_right (abs_nonneg _)).trans
    apply (hc E.shock).mp
    intro U hU
    rw [←shock_link D B z α L hL _ _ (end_time hs)]
    exact (hE _ ((raw_iff D B z α _ hu).mpr hU)).shock
  intro hk
  let Q := (Buried.Hermite.heat a N u H.sum R l+Buried.Hermite.heat a N u H.sum R v)/2
  have hv := (hc Q).mpr (by simpa only [Q,sub_self,abs_zero,add_zero])
  exact ⟨_,fun U hU => (raw_value D B z α L hL U σ hs hN hu hU Q).mpr
    (hv _ ((raw_iff D B z α _ hu).mp hU))⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.raw_iff
#print axioms Kasumi.Fan.raw_first
#print axioms Kasumi.Fan.raw_value
#print axioms Kasumi.Fan.conditional_joint
