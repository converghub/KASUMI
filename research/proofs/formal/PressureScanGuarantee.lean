import PressureScanResult

namespace Kasumi.PressureScan
open Cut Finset
open Buried Buried.Hermite
open BuriedFV
open SlipShock (I)
variable (o : PressureScan.Data) (steps : List ℚ) (η : ℚ)
variable {a : Range} (h : Accepted o steps η a)
  (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
  {A : Train a} (hf : FitsScan D b y α A o.n o.s o.ε (realRow o.raw))

include h hf
theorem consistent :
    ∃ l u, Limits a o.n o.s o.ε (realRow o.raw) l u := by
  have hn := Nat.lt_of_lt_of_le (by decide : 0 < 2) h.length
  exact (available hn h.sample.1).mp
    ⟨_,enters D b y α hn h.sample.1 (count_exact o steps η h) hf⟩

theorem shock_checked :
    |readShock D b y α L hL A (qSteps (course o steps)).sum-↑(mid (certify o η))| ≤
      (rad (certify o η):ℝ) := by
  obtain ⟨l,u,hw⟩ := consistent o steps η h D b y α hf
  have ht := allowed_time h.integrator.schedule
  rw [h.matchTime] at ht ⊢
  rw [←mid_real,←radius_cast,certify_cast o h.model]
  exact certified D b y α h.sample.1 (count_exact o steps η h) L hL ht h.length hw _ hf

theorem estimates :
    Enclosure (exactTerms D α L hL b y A (qSteps (course o steps)))
      (asTerms (answer o steps η).decomposition.terms)
      1 0 (answer o steps η).shockRadius 0 (answer o steps η).decomposition.solverRadius := by
  have hs := shock_checked o steps η h D b y α L hL hf
  have hg : |gross A (qSteps (course o steps)).sum - (grossQ o:ℝ)| ≤ 0 := by
    rw [gross_cast o steps η h,gross_value D b y α h.length h.sample.1 hf,sub_self,abs_zero]
  have he := direct_bound D α L hL b y A (answer o steps η).decomposition.order
    h.integrator.schedule hs hg
  rw [hf.1] at he
  rw [h.integrator.estimate,h.integrator.width]
  exact he

omit h hf in
theorem upper_max {U V : Components} {r v : ℝ} (h : Enclosure U V 1 0 r 0 v) :
    Within (max r v) U V := by
  have h₁ : |U.compression-V.compression| ≤ r := by simpa using h.compression
  have h₂ : |U.shock-V.shock| ≤ r := by simpa using h.shock
  have h₃ : |U.space-V.space| ≤ v := by simpa using h.space
  have hx := le_max_left r v
  have hy := le_max_right r v
  have hz := ((abs_nonneg _).trans h₁).trans hx
  refine ⟨h₁.trans hx,h₂.trans hx,?_,h₃.trans hy,h.time.trans hy,?_⟩
  · rwa [h.friction,sub_self,abs_zero]
  rwa [h.iterate,sub_self,abs_zero]

theorem uniform :
    Within (answer o steps η).jointRadius
      (exactTerms D α L hL b y A (qSteps (course o steps)))
      (asTerms (answer o steps η).decomposition.terms) := by
  have hm : (answer o steps η).jointRadius =
      max (answer o steps η).shockRadius (answer o steps η).decomposition.solverRadius := rfl
  rw [hm,Rat.cast_max]
  exact upper_max (estimates o steps η h D b y α L hL hf)

end Kasumi.PressureScan
#print axioms Kasumi.PressureScan.consistent
#print axioms Kasumi.PressureScan.shock_checked
#print axioms Kasumi.PressureScan.estimates
#print axioms Kasumi.PressureScan.upper_max
#print axioms Kasumi.PressureScan.uniform
