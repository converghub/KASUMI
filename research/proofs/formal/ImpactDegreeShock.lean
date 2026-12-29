import ImpactDegreeRisk
import ImpactQuadraticFlat

/-! Uniform degree limits, including equality at a measured site. The strict thresholds apply only at the point of reversible compression. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Degree
open IntermediateField Module

open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {l r : ι} {L H t p q : ℝ}
  {E : (Plane → ℝ) → Prop}

def Heat (A : ι → Reading) (l r : ι) (E : (Plane → ℝ) → Prop) (v : ℝ) :=
  ∃ F, E F ∧ Reads A F ∧ dissipation A l r F = v

def Rate (A : ι → Reading) (l r : ι) (E : (Plane → ℝ) → Prop) (v : ℝ) :=
  ∃ F, E F ∧ Reads A F ∧ flux A l r * dissipation A l r F = v

structure Complexity (A : ι → Reading) (l r : ι) (E : (Plane → ℝ) → Prop)
    (a b : ℝ) (i j : ℕ) : Prop where
  heat : Sharp (Heat A l r E) a b
  rate : Sharp (Rate A l r E) (flux A l r*a) (flux A l r*b)
  specific : DegreeBound a b i j
  perArea : DegreeBound (flux A l r*a) (flux A l r*b) (2*i) (2*j)

theorem flux_squared (hc : Compressive A l r) (ha : ∀ i, readOver rationals (A i)) :
    (flux A l r)^2 ∈ base := by
  have h := div_pos (sub_pos.mpr hc.2.2.1) (sub_pos.mpr hc.1)
  rw [flux,Real.sq_sqrt h.le]
  exact base.div_mem (base.sub_mem (rr.mp (ha r).2.2.2.1) (rr.mp (ha l).2.2.2.1))
    (base.sub_mem (rr.mp (ha l).1) (rr.mp (ha r).1))

theorem sharp_heat (hw : Range A l r E L H) :
    Sharp (Heat A l r E) ((A r).U-H) ((A r).U-L) :=
  ⟨sub_le_sub_left hw.ordered _,heat_values hw⟩

theorem sharp_rate (hc : Compressive A l r) (hw : Range A l r E L H) :
    Sharp (Rate A l r E) (flux A l r*((A r).U-H)) (flux A l r*((A r).U-L)) :=
  ⟨mul_le_mul_of_nonneg_left (sharp_heat hw).order (Real.sqrt_nonneg _),heat_rate_values hw hc⟩

theorem from_window (hc : Compressive A l r) (ha : ∀ i, readOver rationals (A i))
    (hw : Range A l r E L H) (hl : Binomial L) (hh : Binomial H) :
    Complexity A l r E ((A r).U-H) ((A r).U-L) 2 4 := by
  have bar {x : ℝ} (h : Binomial x) : Binomial ((A r).U-x) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using
      affine_binomial (rr.mp (ha r).2.2.1) (base.neg_mem base.one_mem) h
  have hi := contrasts (bar hh) (bar hl) (flux_squared hc ha)
  exact ⟨sharp_heat hw,sharp_rate hc hw,hi.1,hi.2⟩

theorem upper [Finite ι] (hc : Compressive A l r) (ha : ∀ i, readOver rationals (A i))
    (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : FitsTable t A)
    (ht' : t ∈ rationals) (hp' : p ∈ rationals) (hq' : q ∈ rationals)
    (he : ∃ F, screened t (target A l r) p q F ∧ Reads A F) :
    ∃ a b, Complexity A l r (screened t (target A l r) p q) a b 2 4 := by
  letI : Nonempty ι := ⟨l⟩
  by_cases hn : target A l r ∈ Set.range (site ∘ A)
  · obtain ⟨i,hi⟩ := hn
    have hb : Binomial (A i).U :=
      ⟨_,rr.mp (ha i).2.2.1,0,base.pow_mem base.zero_mem 2,by ring⟩
    exact ⟨_,_,from_window hc ha (range_measured hi.symm he) hb hb⟩
  obtain ⟨F,hF,hr⟩ := he
  have hu := sensor_enter ht (τ := (A r).τ) (σ := (A l).s) hn hF hr
  obtain ⟨a,b,hs⟩ := sensor_solved ht hu
  obtain ⟨⟨u,hl⟩,v,hh⟩ := endpoints hs
  have ho := sensor_over ht' (ha r).1 (ha l).2.1 hp' hq' ha
  have hz := sensor_curvature t (A r).τ (A l).s p q A
  exact ⟨_,_,from_window hc ha (range_screened ht hp hq hf hn hs)
    (binomial (endpoint_over ht hz hu ho hl)) (binomial (endpoint_over ht hz hu ho hh))⟩

end Kasumi.Impact.Envelope.Degree
#print axioms Kasumi.Impact.Envelope.Degree.flux_squared
#print axioms Kasumi.Impact.Envelope.Degree.sharp_heat
#print axioms Kasumi.Impact.Envelope.Degree.sharp_rate
#print axioms Kasumi.Impact.Envelope.Degree.from_window
#print axioms Kasumi.Impact.Envelope.Degree.upper
