import WallLedgerComponents
import WallLedgerCycle
import WallLedgerNormal
import WallLedgerOrders
import WallLedgerRounding
import WallLedgerSupport

/-! Single entry point. Two integral divergence checks and one upward
integer square-root test imply the linked ledger and simultaneous bounds
for every subsequent linear contrast. Stage vectors are data, without
assuming that a chosen pressure iteration converges. -/

noncomputable section
namespace Kasumi.WallLedger
open Kasumi.PressureWork

variable {V E : Type*} [Fintype V] [Fintype E] (m : Incidence V E) (w : Trace V E)
  (τ : ℝ) (r : ℤ) (a : V → ℤ) (dp added : E → ℤ) (T : ℤ)

def Coverage : Prop :=
  let g := grid m
  let s := τ*r
  let u := unpack s w.u
  let v := unpack s w.v
  let c₁ := u + unpack τ dp
  let c₂ := unpack τ added
  let p := unpack τ a
  let z := totals m w
  let lo := retainedLo (s^2 * z.cc) (s^2 * z.A)
  let hi := retainedHi (s^2 * z.cc) (s^2 * (gram w.u w.u : ℝ))
  let k := kinetic g u v
  let d := distanceSq g u v
  StageFacts m τ r w a dp added ∧
  FiveTerms g u p c₁ c₂ v ∧
  linked g u c₁ p lo hi ∧ linked g u c₂ p lo hi ∧ linked g u v p lo hi ∧
  z.limits s T k d ∧
  ∀ α β : ℝ, (2*(α*k+β*d)-offsetMix (z.convert s) α β)^2 ≤ mixWidthSq (z.convert s) α β

variable [DecidableEq V]

theorem snapshot (hc : Checked m w) (ht : 0 ≤ T)
    (ht' : (totals m w).A * (totals m w).B ≤ T^2) :
    Coverage m w τ r a dp added T := by
  let s := τ*r
  have hu := unpack_accept m s hc.1
  have hz := polar_accept m s hc.2
  have hst := rounded_data _ hu (unpack τ a) (unpack s w.u + unpack τ dp)
    (unpack τ added) (unpack s w.v)
  dsimp only at hst
  rw [←unpack_step,unpack_norm,unpack_norm,unpack_norm] at hst
  refine ⟨exact_stages ..,hst.1,hst.2.1,hst.2.2.1,hst.2.2.2,verified m w s hc ht ht',?_⟩
  intro α β
  rw [convert_read]
  exact all_contrasts _ hu hz α β

theorem q48_snapshot (hc : Checked m w) (ht : 0 ≤ T)
    (ht' : (totals m w).A * (totals m w).B ≤ T^2) :
    Coverage m w (1/2^149) (2^101) a dp added T :=
  snapshot m w _ _ a dp added T hc ht ht'

theorem q48_scale : (1/2^149 : ℝ) * (↑(2^101 : ℤ) : ℝ) = 1/2^48 := by norm_num

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.snapshot
#print axioms Kasumi.WallLedger.q48_snapshot
#print axioms Kasumi.WallLedger.q48_scale
