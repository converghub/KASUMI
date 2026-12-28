import DriftRisk
import DriftSupply
import DriftWitness
import DeepFloorReservoir
import UpperRate

noncomputable section
namespace Kasumi.Grid.Deep.Tide.Profile
open Finset Real Large Extra


open Large.Window Band Extra.Multi

variable {a c u v J L scale ε : ℝ} {k n j l a₀ a₁ a₂ a₃ a₄ : ℕ}
  {s : Book} {t : ℕ → ℕ}

/-- The population profile is applied before summing the prior.
Each probe can see at most one sign, even when chosen adaptively. -/
theorem exclude_budget (hx : intercept Chart.record.plan = a) (hy : rise Chart.record.plan = c)
    (hc : 0 ≤ c) (hv : averageWeight a c = v) (hv' : 0 ≤ v)
    (hn : n ≤ 80) (hu : 0 ≤ u)
    (ht : 64*c*n*(n+1:ℝ) ≤ (a+c*(n+1:ℝ)-u)*(10240-k:ℕ))
    (hJ : J = 3360*c) (hL : L = (91/15)*c)
    (he : ε ≤ v*43+J) (hkn : k ≤ 3740)
    (hs : ∀ i ∈ s, i.x ≤ 2*43 ∧ 5077+i.x+k ≤ 10240) (hs' : 0 < scale)
    (h0 : scale*(ε+L) = a₀) (h1 : scale*(v*43+2*J-ε)/denBill = a₁)
    (h2 : scale*v/denBill = a₂) (h3 : scale*u = a₃) (h4 : scale*(269*c) = a₄)
    (hj : j+l ≤ k)
    (hw : verify 10240 5077 k j l (cost a₀ a₁ a₂) a₃ a₄ s t = true) :
    ¬ RandomCan (square 512) (region 512) k ε := by
  have hN : Fintype.card Place = 10240 := by norm_num [Place,Label,Cell]
  have htt : Remains univ (weights a c) k u := by
    apply trimmed u (a+c*(n+1:ℝ))
    rwa [weights_cut _ _ hc _ hn,hN]
  refine barrier (b:=offset a c) (m:=43) hu hv' (by rw [hJ]; positivity) he
    Chart.record.plan.local_read hN (by omega) (by omega) hs ?_ htt
    (Spread.coefficients _ _ hc hkn) hs' (cost_exact h0 h1 h2) h3 h4 hj hw
  intro x h
  have hp := funded x h
  rw [hx,hy] at hp
  refine ⟨h,hp,?_⟩
  rw [← hv,hJ,hL]
  exact chop (by decide : 5077+43 = 5120) a c hc x

/-- A budget of 3725 probes cannot guarantee even 512.02 expected
absolute error on every admissible input of the closed 1024 by 1024 grid. -/
theorem risk_1024 :
    ¬ RandomCan (square 512) (region 512) 3725 (25601/50) := by
  apply exclude_budget (n:=50) (v:=1647557216949/80000000000)
    (u:=211469783406357/10424000000000) (J:=17761257801/250000000)
    (L:=25655150157/200000000000) (scale:=3648400000000000000000000000000000)
    Chart.lower_term Chart.slope_term _ _ _ _ _ _ _ _ _ _ within _ _ _ _ _ _ _ comparison
  all_goals norm_num [averageWeight,denBill,unit]

/-- Necessary number of probes for halving the zero-probe error. -/
theorem lower_1024 : 3726 ≤ K 512 := by
  apply Nat.succ_le_of_lt
  apply lt_of_not_ge
  intro h
  exact risk_1024 ((threshold.mpr h).mono le_rfl (by norm_num))

end Kasumi.Grid.Deep.Tide.Profile
#print axioms Kasumi.Grid.Deep.Tide.Profile.risk_1024
#print axioms Kasumi.Grid.Deep.Tide.Profile.lower_1024
