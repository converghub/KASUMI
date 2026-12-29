import ImpactBlockingTwo
import ImpactBlockingReport

/-! The two-reading thermometer experiment gains an exact fourth benchmark.
With both prices available, the single signed combination
5 T − 4 P suffices. The sharp remaining radius is 49/8. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Two
open Quadratic Set Receipt

def full : Certificate 2 :=
  ⟨⟨4,49,20,2⟩,0,1,⟨.inl (0,1),.inl (1,1),.inl (1,1),4,1,1⟩⟩

theorem full_check : check 1 1 0 0 data l r full = true := by decide +kernel

theorem full_code :
    (formula 1 1 0 0 data l r full.support).denominator = 24 ∧
    (formula 1 1 0 0 data l r full.support).offset = 516 ∧
    (formula 1 1 0 0 data l r full.support).pressure = 48 ∧
    (formula 1 1 0 0 data l r full.support).temperature = -60 := by decide +kernel

theorem right_energy : (A r).U = 64 := by
  norm_num [A,table,r,data,reading,value,List.get]

theorem target_eq : target A l r = pair 1 0 := by
  norm_num [target,A,l,r,table,data,reading,value,List.get]

def optimal (s : Quote) := (85-4*s.1+5*s.2)/2

theorem explicit :
    predict (heatEstimator 1 1 0 0 data l r full) = optimal := by
  obtain ⟨h0,h1,h2,h3⟩ := full_code
  funext s
  rw [heatEstimator,predict_transform,predict,decode]
  dsimp only
  change _ + (A r).U = _
  rw [h0,h1,h2,h3,right_energy]
  norm_num [value,optimal]
  ring

theorem full_minimax :
    HeatRisk 1 0 0 A l r optimal (49/8) ∧
    ∀ B, (∃ g, HeatRisk 1 0 0 A l r g B) ↔ 49/8 ≤ B := by
  have h := report audited hidden (by decide) (by decide) full_check (by decide +kernel)
  dsimp only at h
  rw [explicit,show scoreOf full / 2 = 49/8 by norm_num [scoreOf,full,value]] at h
  simpa only [A,show value 1 1 = 1 by norm_num [value],
    show value 1 0 = 0 by norm_num [value]] using h.2

theorem positive_prices (F : Plane → ℝ) :
    screened 1 (pair 1 0) 0 0 F ↔ BoundedLaw 1 F := by
  refine ⟨fun h => h.1,fun h => ?_⟩
  exact ⟨h,neg_pos.mpr (h _).1.gradient.1,(h _).1.gradient.2⟩

theorem caloric (g : Quote → ℝ) (B : ℝ) :
    HeatRisk 1 0 0 A l r g B ↔
    ∀ F, BoundedLaw 1 F → Reads A F →
      |64-F (pair 1 0)-g (observe F (pair 1 0))| ≤ B := by
  constructor
  · intro h F hF hr
    have hs : screened 1 (target A l r) 0 0 F := by
      rw [target_eq,positive_prices]
      exact hF
    have he := h F hs hr
    rwa [dissipation,(hr r).1,target_eq,right_energy] at he
  intro h F hF hr
  rw [dissipation,(hr r).1,target_eq,right_energy]
  exact h F hF.1 hr

end Kasumi.Impact.Envelope.Blocking.Two
#print axioms Kasumi.Impact.Envelope.Blocking.Two.full_check
#print axioms Kasumi.Impact.Envelope.Blocking.Two.full_code
#print axioms Kasumi.Impact.Envelope.Blocking.Two.right_energy
#print axioms Kasumi.Impact.Envelope.Blocking.Two.target_eq
#print axioms Kasumi.Impact.Envelope.Blocking.Two.explicit
#print axioms Kasumi.Impact.Envelope.Blocking.Two.full_minimax
#print axioms Kasumi.Impact.Envelope.Blocking.Two.positive_prices
#print axioms Kasumi.Impact.Envelope.Blocking.Two.caloric
