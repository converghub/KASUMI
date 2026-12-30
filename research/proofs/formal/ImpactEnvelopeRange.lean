import ImpactEnvelopeObserved
import ImpactQuadraticDecision

/-! A single observation theorem covers free, bounded, screened and exactly measured caloric models. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace


variable {ι : Type*} {A : ι → Reading} {l r i : ι} {L H v t p q : ℝ}
variable {Eligible : (Plane → ℝ) → Prop}

def spread (L H : ℝ) := if L = H then ({L} : Set ℝ) else Ioo L H

structure Range (A : ι → Reading) (l r : ι) (Eligible : (Plane → ℝ) → Prop)
    (L H : ℝ) : Prop where
  ordered : L ≤ H
  exactValue : ∀ u, (∃ F, Eligible F ∧ Reads A F ∧ F (target A l r) = u) ↔ u ∈ spread L H

theorem spread_center (h : L ≤ H) : (L+H)/2 ∈ spread L H := by
  unfold spread
  split
  · rw [mem_singleton_iff]
    linarith
  rw [mem_Ioo]
  constructor <;> linarith [lt_of_le_of_ne h (by assumption)]

theorem spread_closure (h : L ≤ H) : closure (spread L H) = Icc L H := by
  rcases h.eq_or_lt with rfl | hh
  · simp [spread]
  rw [spread,if_neg hh.ne,closure_Ioo hh.ne]

theorem range_measured (h : target A l r = site (A i))
    (he : ∃ F, Eligible F ∧ Reads A F) :
    Range A l r Eligible (A i).U (A i).U := by
  refine ⟨le_rfl,fun u => ?_⟩
  rw [spread,if_pos rfl,mem_singleton_iff]
  constructor
  · rintro ⟨F,_,hr,rfl⟩
    exact (measured l r h hr).1
  rintro rfl
  obtain ⟨F,hF,hr⟩ := he
  exact ⟨_,hF,hr,(measured l r h hr).1⟩

theorem range_free (ha : Answer A (A r).τ (A l).s L H) : Range A l r Stable L H := by
  refine ⟨ha.1.le,fun u => ?_⟩
  rw [spread,if_neg ha.1.ne]
  exact Set.ext_iff.mp ha.2.2.1 u

theorem range_capped (ha : Quadratic.Complete A t (A r).τ (A l).s L H) :
    Range A l r (BoundedLaw t) L H := by
  refine ⟨ha.solved.lt.le,fun u => ?_⟩
  rw [spread,if_neg ha.solved.lt.ne]
  exact Set.ext_iff.mp ha.pointwise u

theorem range_screened [Finite ι] (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : FitsTable t A) (hn : target A l r ∉ range (site ∘ A))
    (hh : Quadratic.Solved (Quadratic.sensor t (A r).τ (A l).s p q A) L H) :
    Range A l r (Quadratic.screened t (target A l r) p q) L H := by
  letI : Nonempty ι := ⟨l⟩
  refine ⟨hh.lt.le,fun u => ?_⟩
  rw [spread,if_neg hh.lt.ne]
  exact (Quadratic.sensor_iff ht hp hq ha hn).trans (hh.interior u)

theorem range_exists (h : Range A l r Eligible L H) : ∃ F, Eligible F ∧ Reads A F := by
  obtain ⟨F,hF,hr,_⟩ := (h.exactValue _).mpr (spread_center h.ordered)
  exact ⟨_,hF,hr⟩

theorem heat_values (h : Range A l r Eligible L H) (v : ℝ) :
    (∃ F, Eligible F ∧ Reads A F ∧ dissipation A l r F = v) ↔
    v ∈ spread ((A r).U-H) ((A r).U-L) := by
  have hs : v ∈ spread ((A r).U-H) ((A r).U-L) ↔ (A r).U-v ∈ spread L H := by
    by_cases hh : L = H
    · subst H
      simp only [spread,if_pos,mem_singleton_iff]
      constructor <;> intro he <;> linarith
    have hm : (A r).U-H ≠ (A r).U-L := by intro he; apply hh; linarith
    rw [spread,if_neg hm,spread,if_neg hh,mem_Ioo,mem_Ioo]
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
  rw [hs,←h.exactValue]
  constructor
  · rintro ⟨F,hF,hr,rfl⟩
    exact ⟨_,hF,hr,by rw [dissipation,(hr r).1,sub_sub_cancel]⟩
  rintro ⟨F,hF,hr,he⟩
  exact ⟨_,hF,hr,by rw [dissipation,(hr r).1,he,sub_sub_cancel]⟩

theorem heat_rate_values (h : Range A l r Eligible L H) (hc : Compressive A l r) (v : ℝ) :
    let m := flux A l r
    (∃ F, Eligible F ∧ Reads A F ∧ m*dissipation A l r F = v) ↔
    v ∈ spread (m*((A r).U-H)) (m*((A r).U-L)) := by
  obtain ⟨_,_,hr⟩ := range_exists h
  have hm := (rankine_hugoniot l r hc hr).1
  let m := flux A l r
  have hx (a b : ℝ) : v ∈ spread (m*a) (m*b) ↔ v/m ∈ spread a b := by
    by_cases he : a = b
    · subst b
      simp [m,spread,div_eq_iff hm.ne',mul_comm]
    have hne := mt (mul_left_cancel₀ hm.ne') he
    rw [spread,if_neg hne,spread,if_neg he,mem_Ioo,mem_Ioo,lt_div_iff₀ hm,div_lt_iff₀ hm]
    simp [m,mul_comm]
  dsimp only
  rw [hx,←heat_values h]
  exact exists_congr fun F => and_congr_right fun _ => and_congr_right fun _ => by
    rw [eq_div_iff hm.ne',mul_comm]

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.spread_center
#print axioms Kasumi.Impact.Envelope.spread_closure
#print axioms Kasumi.Impact.Envelope.range_measured
#print axioms Kasumi.Impact.Envelope.range_free
#print axioms Kasumi.Impact.Envelope.range_capped
#print axioms Kasumi.Impact.Envelope.range_screened
#print axioms Kasumi.Impact.Envelope.range_exists
#print axioms Kasumi.Impact.Envelope.heat_values
#print axioms Kasumi.Impact.Envelope.heat_rate_values
