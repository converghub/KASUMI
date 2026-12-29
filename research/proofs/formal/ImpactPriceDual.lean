import ImpactPriceBox

/-! A sublinear extension on the kernel. No rank condition, no strict feasibility and no division by instrument tolerances. -/
noncomputable section
namespace Kasumi.Impact.Price
open Set Filter
open scoped Topology
open Envelope.Observation (row decomposition)

variable {X I N : Type*} [AddCommGroup X] [Module ℝ X] [Fintype I] [Fintype N]
variable (A : X →ₗ[ℝ] I → ℝ) (q : X →ₗ[ℝ] ℝ)
variable (B : (N → ℝ) →ₗ[ℝ] I → ℝ) (z : (N → ℝ) →ₗ[ℝ] ℝ)

def signal := A.comp (LinearMap.fst ℝ X (N → ℝ)) - B.comp (LinearMap.snd ℝ X (N → ℝ))

def total := q.comp (LinearMap.fst ℝ X (N → ℝ)) - z.comp (LinearMap.snd ℝ X (N → ℝ))

variable {r : ℝ}

omit [Fintype I] in
theorem extension (hr : 0 ≤ r) (h : bounded A q B z r) :
    ∃ g : (X × (N → ℝ)) →ₗ[ℝ] ℝ, (∀ x, signal A B x = 0 → g x = total q z x) ∧
      ∀ x, |g x| ≤ r * ‖x.2‖ := by
  let S := LinearMap.ker (signal A B)
  have he (x : S) : total q z x ≤ r * ‖x.val.2‖ :=
    (le_abs_self _).trans (h _ _ (sub_eq_zero.mp x.property))
  obtain ⟨g,hg,hb⟩ := exists_extension_of_le_sublinear ((total q z).toPMap S)
    (fun x => r * ‖x.2‖) (fun c hc x => by
      change r * ‖c • x.2‖ = _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,mul_left_comm])
    (fun x y => by
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hr) he
  refine ⟨g,fun x hx => hg ⟨x,hx⟩,fun x => abs_le.mpr ⟨?_,hb x⟩⟩
  simpa only [map_neg,Prod.snd_neg,norm_neg,neg_le] using hb (-x)

theorem certificate (hr : 0 ≤ r) (h : bounded A q B z r) :
    price A q B z r := by
  obtain ⟨g,hg,hb⟩ := extension A q B z hr h
  obtain ⟨c,hc⟩ := factor (signal A B) (total q z - g)
    (fun x hx => sub_eq_zero.mpr (hg x hx).symm)
  refine ⟨c,fun x => ?_,?_⟩
  · have h0 : g (x,0) = 0 := abs_nonpos_iff.mp (by simpa using hb (x,0))
    simpa [signal,total,h0] using hc (x,0)
  obtain ⟨ξ,hn,he⟩ := fee_attained (gap B z c)
  have hm := hc (0,ξ)
  simp only [signal,total,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.fst_apply,
    LinearMap.snd_apply,map_zero,zero_sub,dotProduct_neg] at hm
  rw [charge,←he,gap_eq]
  have hl : |g (0,ξ)| ≤ r := (hb (0,ξ)).trans (mul_le_of_le_one_right hr hn)
  linarith only [hm,(le_abs_self _).trans hl]

theorem dual (hr : 0 ≤ r) :
    bounded A q B z r ↔ price A q B z r :=
  ⟨certificate A q B z hr,sound A q B z⟩

end Kasumi.Impact.Price
#print axioms Kasumi.Impact.Price.extension
#print axioms Kasumi.Impact.Price.certificate
#print axioms Kasumi.Impact.Price.dual
