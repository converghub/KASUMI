import RawRankReturn

/-! The returned six entries have simultaneous excess strictly below half the requested tolerance. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}
open BuriedFV
variable {B : List Span} {rs : List Cut} {r : Summary} {grid : List ℚ} {η R : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {J : Span} {S : List Band}

variable (h : Endpoint o S J grid η a)
include h

theorem direct_enclosure (ha : Conforms D g y₀ α o S A) :
    Enclosure (exactTerms D α L hL g y₀ A (qSteps (course o grid)))
      (asTerms (emit o J grid η).solution.terms)
      1 0 (emit o J grid η).heatRadius 0 (emit o J grid η).solution.solverRadius := by
  have hs := observed_heat D g y₀ α L hL h ha
  rw [←h.time] at hs
  have hg : |gross A (qSteps (course o grid)).sum-(grossQ o:ℝ)| ≤ 0 := by
    rw [gross_value D g y₀ α h.base.length h.base.sample ha.1,h.time,
      show caloric a o.n o.s o.t (realRow o.raw)=(grossQ o:ℝ) by
        simp [grossQ,caloric,read_exact o h.base.model],sub_self,abs_zero]
  have hh := direct_bound D α L hL g y₀ A (emit o J grid η).solution.order
    h.integrator.schedule hs hg
  rw [ha.1.1] at hh
  rw [h.integrator.estimate,h.integrator.width]
  exact hh

theorem entire_bound (ha : Conforms D g y₀ α o S A) :
    Within (emit o J grid η).joint (exactTerms D α L hL g y₀ A (qSteps (course o grid)))
      (asTerms (emit o J grid η).solution.terms) := by
  have hj : (emit o J grid η).joint =
      max (emit o J grid η).heatRadius (emit o J grid η).solution.solverRadius := rfl
  rw [hj,Rat.cast_max]
  exact upper_max (direct_enclosure D g y₀ α L hL h ha)

theorem relative_cost (ha : Conforms D g y₀ α o S A) (K : ℝ) (O : Components)
    (hb : ∀ B : Train a, Conforms D g y₀ α o S B →
      Within K (exactTerms D α L hL g y₀ B (qSteps (course o grid))) O) :
    ((emit o J grid η).joint:ℝ)<K+(η:ℝ)/2 := by
  have hr := (computed_price D g y₀ α L hL h K).mp ⟨O,hb⟩
  have hn := (abs_nonneg _).trans (hb _ ha).shock
  have hh : ((emit o J grid η).solution.solverRadius:ℝ)<(η:ℝ)/2 := by
    exact_mod_cast h.integrator.tolerance.2
  have hp : (0:ℝ)<η := by exact_mod_cast h.positive
  have hj : (emit o J grid η).joint =
      max (emit o J grid η).heatRadius (emit o J grid η).solution.solverRadius := rfl
  rw [hj,Rat.cast_max,max_lt_iff]
  exact ⟨by linarith only [hr,hp],by linarith only [hh,hn]⟩

end Kasumi.RawRank
#print axioms Kasumi.RawRank.direct_enclosure
#print axioms Kasumi.RawRank.entire_bound
#print axioms Kasumi.RawRank.relative_cost
