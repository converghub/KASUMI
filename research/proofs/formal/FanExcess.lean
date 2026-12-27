import FanCertificate

/-! The algorithm decides physical consistency of the data. Every returned joint radius lies below every defensible common radius plus the requested positive excess. -/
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

open Buried (Train)
open BuriedFV (Components Within QTerms asTerms qSteps)
open PressureScan (Data On T readQ course Accepted realRow)
variable {a : Range} (o : Data) (steps : List ℚ) (η : ℚ)
variable (α Λ : ℚ) (m : Option ℕ)

open PressureScan (certify rad)
open Cut (mid)
variable (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (hΛ : (Λ:ℝ)=∑ i,L i)
variable (h : Accepted o steps (η/2) a)

variable (D B z : ℝ)
variable {S : Train a} (hf : compatible D B z o α S)

include h hf
theorem sharp_excess (K : ℝ) (E : Components)
    (hK : ∀ U : Train a, compatible D B z o α U →
      Within K (actual D B z α L hL U (constantPolicy m) (grid steps)) E) :
    ((report o steps η α Λ m).simultaneous:ℝ) < K+η := by
  have ht := end_time (accepted_grid o steps η h)
  have hx := (raw_iff D B z α S h.sample.1).mp hf
  obtain ⟨l,u,hl⟩ := PressureScan.consistent o steps (η/2) h D (fun _ => z) 0 α hx
  have hp : (0:ℝ) < ↑(η/2:ℚ) := by exact_mod_cast h.positive
  have hh := (Buried.Hermite.within_any D (fun _ => z) 0 α h.sample.1
    (PressureScan.count_exact o steps (η/2) h) L hL ht h.length hl hp).2 E.shock K
    (by
      intro U hU
      rw [←shock_link _ B _ _ _ _ _ _ ht]
      exact (hK _ ((raw_iff D B z α U h.sample.1).mpr hU)).shock)
  rw [accepted_sum o steps η h] at hh
  have hη : 0 < η := by linarith only [h.positive]
  have hr := remainder_small o η hη
  change ((rad (certify o (η/2))+qRemainder o η:ℚ):ℝ) < K+η
  rw [Rat.cast_add,←PressureScan.radius_cast,PressureScan.certify_cast o h.model]
  rw [Rat.cast_div,Rat.cast_ofNat] at hh ⊢
  linarith only [hh,hr]

omit h hf in
theorem feasible_iff (h : Accepted o steps (η/2) a) (r : PressureScan.Report) :
    (PressureScan.locate o r).yes=true ↔ ∃ U : Train a, compatible D B z o α U := by
  rw [PressureScan.locate_iff o h.model (by have := h.length;omega)
    (by exact_mod_cast h.sample.1) D (fun _ => z) 0 α h.zero]
  exact exists_congr (fun U => (raw_iff D B z α U h.sample.1).symm)

omit h hf in
theorem diagnose_sound {r : Certificate} (hr : diagnose o steps η α Λ m=some (some r)) :
    r=report o steps η α Λ m ∧ 0 ≤ Λ ∧ ∃ a, Accepted o steps (η/2) a ∧
      ∃ U : Train a, compatible D B z o α U := by
  rw [diagnose] at hr
  split at hr
  · contradiction
  rename_i hv
  obtain ⟨⟨f,v⟩,hf,he⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨_,rfl,a,h⟩ := PressureScan.heard o steps (η/2) hf
  simp only at he
  split at he
  · rename_i hy
    exact ⟨(Option.some.inj he).symm,le_of_not_gt hv,a,h,
      (feasible_iff o steps η α D B z h v).mp hy⟩
  contradiction

omit h hf in
theorem diagnose_reject (hr : diagnose o steps η α Λ m=some none) :
    ∃ a, Accepted o steps (η/2) a ∧ ¬∃ U : Train a, compatible D B z o α U := by
  rw [diagnose] at hr
  split at hr
  · contradiction
  obtain ⟨⟨f,v⟩,hf,he⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨_,rfl,a,h⟩ := PressureScan.heard o steps (η/2) hf
  refine ⟨a,h,fun hw => ?_⟩
  have hy := (feasible_iff o steps η α D B z h v).mpr hw
  simp [hy] at he

end Kasumi.Fan
#print axioms Kasumi.Fan.sharp_excess
#print axioms Kasumi.Fan.feasible_iff
#print axioms Kasumi.Fan.diagnose_sound
#print axioms Kasumi.Fan.diagnose_reject
