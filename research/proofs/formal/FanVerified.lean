import FanSaturation
import FanPairOptimal

/-! An arbitrary known temperature update, including an inexact solve, can be monitored without changing the optimal two-channel radius. No pressure information is used by this estimator. -/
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

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

open WeightedGraph (pair op mean)
open FullKrylov (space grade Minimizes)
variable {δ c d : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ)
variable {U W R : Temp} {q : Cell}

variable (Φ : Advance) {H : List ℝ} (hs : Schedule a t H)
open Buried (Train)
open BuriedFV (Components Within closeSum)


def monitoredEstimate (a : Range) (α : ℝ) (L : I → ℝ) (Φ : Advance) (H : List ℝ)
    (N : ℕ) (u ε : ℝ) (v : Channels) : Components :=
  {budgeted a α L implicitRule H N u ε v with iterate:=N*signedError a α Φ H}
def monitoredRisk (a : Range) (H : List ℝ) (N : ℕ) (u ε K : ℝ)
    (E : Channels → Components) : Prop :=
  ∀ T : Train a, T.points.length=N → ∀ v, gap₁ v (signals D B z α T u) ≤ ε →
    Within K (physicalTotal D B z α L hL T Φ H) (E v)

variable {u ε K : ℝ} {N : ℕ} (hs₀ : Schedule a 0 H) (hu : u ∈ Icc 0 (window a))
    (ha : α ≠ 0) (hN : 0 < N) (he : 0 ≤ ε) (hp : positive (resultT a α Φ H))

include hs₀ hu ha hp
theorem monitored_upper (N : ℕ) (ε : ℝ) :
    monitoredRisk D B z α L hL Φ a H N u ε (risk a N u H.sum ε)
      (monitoredEstimate a α L Φ H N u ε) := by
  intro T hn v hv
  have hh := risk_upper D B z α L hL implicitRule hs₀ hu ha N ε T hn v hv
  exact ⟨hh.work,hh.shock,hh.friction,hh.space,hh.time,by
    rw [(feedback_sum _ _ _ _ _ _ Φ hs₀ T hp).2.1,hn,monitoredEstimate]
    simp only [sub_self,abs_zero]
    exact (abs_nonneg _).trans hh.shock⟩

include hN he
omit hp in
theorem monitored_lower {E : Channels → Components}
    (hv : monitoredRisk D B z α L hL Φ a H N u ε K E) : risk a N u H.sum ε ≤ K := by
  apply risk_lower D B z α L hL implicitRule hs₀ hu ha hN he
    (E:=fun v => {E v with iterate:=0})
  intro T hn v hg
  have hh := hv T hn v hg
  refine ⟨hh.work,hh.shock,hh.friction,hh.space,hh.time,?_⟩
  simp only [actual,iterationError,sub_self,abs_zero]
  exact (abs_nonneg _).trans hh.shock

theorem monitored_minimax (K : ℝ) :
    (∃ E, monitoredRisk D B z α L hL Φ a H N u ε K E) ↔
      min (shockSlope a u H.sum*ε) (2*H.sum*N*(a.hi-a.lo)) ≤ K := by
  rw [←radius_value a N hu.1 (end_time hs₀).1]
  exact ⟨fun ⟨_,hv⟩ => monitored_lower D B z α L hL Φ hs₀ hu ha hN he hv,
    fun hk => ⟨_,fun T hn v hv =>
      looser (monitored_upper D B z α L hL Φ hs₀ hu ha hp N ε T hn v hv) hk⟩⟩

theorem verified (M : ℝ) (hm : 0 ≤ M) :
    speedMach (value (M*√2) 0 0 (outerLayer 1) 0 2 1)=M ∧
    (∀ T : Train a, T.points.length=N →
      Calculation (M*√2) 0 z α L hL T implicitRule H ∧
      closeSum (physicalTotal (M*√2) 0 z α L hL T Φ H)=trialGain (M*√2) 0 z α L hL T Φ H ∧
      (physicalTotal (M*√2) 0 z α L hL T Φ H).iterate=N*signedError a α Φ H ∧
      |(physicalTotal (M*√2) 0 z α L hL T Φ H).iterate| ≤
        N*(16*BuriedFV.density a*monitoredBound a α Φ H)) ∧
    resultT a α (runCG a 1) H=finalT a α implicitRule H ∧
    (∀ i, |resultT a α Φ H i-finalT a α implicitRule H i| ≤ monitoredBound a α Φ H) ∧
    monitoredRisk (M*√2) 0 z α L hL Φ a H N u ε (risk a N u H.sum ε)
      (monitoredEstimate a α L Φ H N u ε) ∧
    (∀ K, (∃ E, monitoredRisk (M*√2) 0 z α L hL Φ a H N u ε K E) ↔
      min (shockSlope a u H.sum*ε) (2*H.sum*N*(a.hi-a.lo)) ≤ K) := by
  refine ⟨?_,?_,result_cg α hs₀ 1 (Or.inl rfl),monitored_phase α Φ hs₀,
    monitored_upper _ _ _ _ _ _ _ hs₀ hu ha hp _ _,
    monitored_minimax _ _ _ _ _ _ _ hs₀ hu ha hN he hp⟩
  · simpa only [one_mul] using edge_mach 1 M hm
  intro T hn
  rw [←hn] at hN ⊢
  exact ⟨calculation _ _ _ _ _ _ _ _ hs₀ hN,feedback_sum _ _ _ _ _ _ _ hs₀ T hp⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.monitored_upper
#print axioms Kasumi.Fan.monitored_lower
#print axioms Kasumi.Fan.monitored_minimax
#print axioms Kasumi.Fan.verified
