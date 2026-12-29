import ImpactEnvelopeCertificate
import ImpactEnvelopeHeat

/-! Sharp heat, mass flux and minimax estimation from a table certificate. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {A : ι → Reading} {F : Plane → ℝ} {τ s u L H : ℝ}


variable (l r : ι)

def Compressive (A : ι → Reading) (l r : ι) :=
  (A r).τ < (A l).τ ∧ (A l).s < (A r).s ∧ (A l).P < (A r).P ∧
  (A r).U - (A l).U = ((A l).P + (A r).P)/2*((A l).τ - (A r).τ)

def flux (A : ι → Reading) (l r : ι) :=
  Real.sqrt (((A r).P - (A l).P)/((A l).τ - (A r).τ))

def target (A : ι → Reading) (l r : ι) := pair (A r).τ (A l).s

def dissipation (A : ι → Reading) (l r : ι) (F : Plane → ℝ) :=
  F (site (A r)) - F (target A l r)

def stored (A : ι → Reading) (l r : ι) (F : Plane → ℝ) :=
  F (target A l r) - F (site (A l))

theorem rankine_hugoniot (h : Compressive A l r) (hr : Reads A F) :
    let m := flux A l r
    let v := m * (A l).τ
    let w := m * (A r).τ
    0 < m ∧ m * v + (A l).P = m * w + (A r).P ∧
    m*(F (site (A l))+v^2/2) + (A l).P*v = m*(F (site (A r))+w^2/2) + (A r).P*w ∧
    0 < m*((A r).s - (A l).s) ∧
    stored A l r F + dissipation A l r F = (A r).U - (A l).U := by
  let m := flux A l r
  have hd := sub_pos.mpr h.1
  have hp := sub_pos.mpr h.2.2.1
  have hm : 0 < m := Real.sqrt_pos.mpr (div_pos hp hd)
  have hs : m^2 * ((A l).τ - (A r).τ) = (A r).P - (A l).P := by
    rw [show m = Real.sqrt (((A r).P-(A l).P)/((A l).τ-(A r).τ)) from rfl,
      Real.sq_sqrt (div_pos hp hd).le, div_mul_cancel₀ _ hd.ne']
  refine ⟨hm,by change m*(m*(A l).τ) + _ = m*(m*(A r).τ) + _; linarith,
    ?_,mul_pos hm (sub_pos.mpr h.2.1),?_⟩
  · rw [(hr l).1,(hr r).1]
    change m * (_ + (m*(A l).τ)^2/2) + _*(m*(A l).τ) =
      m * (_ + (m*(A r).τ)^2/2) + _*(m*(A r).τ)
    linear_combination m*((A l).τ+(A r).τ)/2*hs - m*h.2.2.2
  · rw [stored,dissipation,(hr l).1,(hr r).1]
    ring

theorem release_range (h : Answer A (A r).τ (A l).s L H) (q : ℝ) :
    (∃ F, Stable F ∧ Reads A F ∧ dissipation A l r F = q) ↔
      q ∈ Ioo ((A r).U-H) ((A r).U-L) := by
  constructor
  · rintro ⟨F,hF,he,rfl⟩
    have h' : F (target A l r) ∈ Ioo L H :=
      h.2.2.1 ▸ (show F (target A l r) ∈
        {v | ∃ G, Stable G ∧ Reads A G ∧ G (target A l r) = v} from ⟨F,hF,he,rfl⟩)
    rw [dissipation,(he r).1]
    exact ⟨sub_lt_sub_left h'.2 _,sub_lt_sub_left h'.1 _⟩
  · intro hq
    have hv : (A r).U-q ∈ Ioo L H := ⟨by linarith [hq.2],by linarith [hq.1]⟩
    rw [←h.2.2.1] at hv
    obtain ⟨F,hF,he,hq'⟩ := hv
    exact ⟨F,hF,he,by rw [dissipation,(he r).1,target,hq',sub_sub_cancel]⟩

theorem release_risk (h : Answer A (A r).τ (A l).s L H) (y radius : ℝ) :
    (∀ F, Stable F → Reads A F → |dissipation A l r F - y| ≤ radius) ↔
    |y-((A r).U-(L+H)/2)| + (H-L)/2 ≤ radius := by
  have ha := Interface.Germ.open_minimax (sub_lt_sub_left h.1 (A r).U) y radius
  rw [show ((A r).U-H+((A r).U-L))/2 = (A r).U-(L+H)/2 by ring,
    show (A r).U-L-((A r).U-H) = H-L by ring] at ha
  rw [←ha]
  constructor
  · intro he q hq
    obtain ⟨F,hF,hr,rfl⟩ := (release_range l r h q).mpr hq
    exact he F hF hr
  exact fun hh F hF hr => hh _ ((release_range l r h _).mp ⟨F,hF,hr,rfl⟩)

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.rankine_hugoniot
#print axioms Kasumi.Impact.Envelope.release_range
#print axioms Kasumi.Impact.Envelope.release_risk
