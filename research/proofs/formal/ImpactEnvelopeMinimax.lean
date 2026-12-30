import ImpactEnvelopeRange

/-! Sharp risk for any linear readout of the reversible and irreversible parts. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {A : ι → Reading} {l r : ι} {L H : ℝ}
variable {Eligible : (Plane → ℝ) → Prop}


theorem affine_spread (h : L ≤ H) (a b y : ℝ) :
    (∀ x ∈ spread L H, |a*x+b| ≤ y) ↔
      |a*((L+H)/2)+b| + |a| *((H-L)/2) ≤ y := by
  have hd : 0 ≤ (H-L)/2 := div_nonneg (sub_nonneg.mpr h) (by norm_num)
  have h1 : |a| *((H-L)/2) = |a*((H-L)/2)| := by rw [abs_mul,abs_of_nonneg hd]
  constructor
  · intro he
    have hc : IsClosed {x | |a*x+b| ≤ y} := isClosed_le (by fun_prop) continuous_const
    have hi := closure_minimal (show spread L H ⊆ {x | |a*x+b| ≤ y} from fun _ => he _) hc
    rw [spread_closure h] at hi
    have hl : |a*L+b| ≤ y := hi (left_mem_Icc.mpr h)
    have hr : |a*H+b| ≤ y := hi (right_mem_Icc.mpr h)
    rw [h1]
    rw [abs_le] at hl hr
    rcases abs_cases (a*((L+H)/2)+b) with hm | hm <;>
      rcases abs_cases (a*((H-L)/2)) with hh | hh <;>
      rw [hm.1,hh.1] <;> linarith
  intro he x hx
  have hv := (spread_closure h).subset (subset_closure hx)
  have hm : |x-(L+H)/2| ≤ (H-L)/2 :=
    abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hh := mul_le_mul_of_nonneg_left hm (abs_nonneg a)
  rw [←abs_mul] at hh
  rw [show a*x+b = (a*((L+H)/2)+b) + a*(x-(L+H)/2) by ring]
  exact (abs_add_le _ _).trans ((add_le_add le_rfl hh).trans he)

theorem work_heat (h : Range A l r Eligible L H) (α β estimate radius : ℝ) :
    (∀ F, Eligible F → Reads A F →
      |α*stored A l r F + β*dissipation A l r F - estimate| ≤ radius) ↔
    |α*((L+H)/2-(A l).U)+β*((A r).U-(L+H)/2)-estimate| + |α-β| *((H-L)/2) ≤ radius := by
  let d := β*(A r).U-α*(A l).U-estimate
  have he (x) : α*(x-(A l).U)+β*((A r).U-x)-estimate = (α-β)*x+d := by unfold d; ring
  rw [he,←affine_spread h.ordered]
  constructor
  · intro hp x hx
    obtain ⟨F,hF,hr,rfl⟩ := (h.exactValue _).mpr hx
    have hp' := hp F hF hr
    rw [stored,dissipation,(hr l).1,(hr r).1,he] at hp'
    exact hp'
  intro hp F hF hr
  rw [stored,dissipation,(hr l).1,(hr r).1,he]
  exact hp _ ((h.exactValue _).mp ⟨_,hF,hr,rfl⟩)

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.affine_spread
#print axioms Kasumi.Impact.Envelope.work_heat
