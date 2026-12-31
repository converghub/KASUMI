import ImpactEnvelopeTriples
import ImpactEnvelopeCone
import ImpactEnvelopeUnion

/-! A three-point probability average can constrain the energy at a fourth state. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace


variable (p : Plane) (f : Plane → ℝ)

def Covers (x : Fin 3 → Plane) (w : Fin 3 → ℝ) :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
  (∑ i, w i * (x i 0 - p 0)) ≤ 0 ∧ (∑ i, w i * (p 1 - x i 1)) ≤ 0

def average (x : Fin 3 → Plane) (w : Fin 3 → ℝ) := ∑ i, w i * f (x i)

def Direct (S : Set Plane) (u : ℝ) :=
  ∃ P T : ℝ, 0 < P ∧ 0 < T ∧ ∀ y ∈ S, u + slope P T (y-p) < f y

def Upper (S : Set Plane) (u : ℝ) :=
  ∀ x : Fin 3 → Plane, (∀ j, x j ∈ S) → ∀ w, Covers p x w → u < average f x w

variable {p f} {S : Set Plane} {u : ℝ}

theorem difference (y : Plane) (P T : ℝ) :
    u + slope P T (y-p) < f y ↔ 0 < f y - u + P * (y 0-p 0) + T * (p 1-y 1) := by
  rw [slope_apply,PiLp.sub_apply,PiLp.sub_apply]
  constructor <;> intro h <;> linarith

theorem average_pos {x : Fin 3 → Plane} {w : Fin 3 → ℝ} (hm : (∑ i, w i) = 1) :
    0 < (∑ i, w i * (f (x i) - u)) ↔ u < average f x w := by
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hm,one_mul,sub_pos,average]

theorem direct_bound (h : Direct p f S u) : Upper p f S u := by
  rintro x hx w ⟨hw,hm,hv,hs⟩
  obtain ⟨P,T,hP,hT,hh⟩ := h
  apply (average_pos hm).mp
  exact (positive_dual (fun i => x i 0-p 0) (fun i => p 1-x i 1) (fun i => f (x i)-u)).mp
    ⟨P,T,hP,hT,fun i => (difference _ P T).mp (hh _ (hx i))⟩ w hw hm hv hs

theorem direct_iff (hc : IsCompact S) (hf : ContinuousOn f S) :
    Direct p f S u ↔ Upper p f S u := by
  refine ⟨direct_bound,fun h => ?_⟩
  letI := isCompact_iff_compactSpace.mp hc
  have ha : Continuous (fun y : S => (y : Plane) 0 - p 0) :=
    ((EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).continuous.comp continuous_subtype_val).sub
      continuous_const
  have hb : Continuous (fun y : S => p 1 - (y : Plane) 1) :=
    continuous_const.sub
      ((EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).continuous.comp continuous_subtype_val)
  have cc : Continuous (fun y : S => f y - u) :=
    (continuousOn_iff_continuous_restrict.mp hf).sub continuous_const
  have hq := compact_triples ha hb cc
  have hl : ∃ P T : ℝ, 0 < P ∧ 0 < T ∧ ∀ y : S,
      0 < f y - u + P * ((y : Plane) 0 - p 0) + T * (p 1 - (y : Plane) 1) := by
    apply hq.mpr
    intro x w hw hm hv hs
    let X := fun i => (x i).val
    exact (average_pos (f := f) (x := X) (u := u) hm).mpr
      (h X (fun j => (x j).property) w ⟨hw,hm,hv,hs⟩)
  obtain ⟨P,T,hP,hT,H⟩ := hl
  exact ⟨P,T,hP,hT,fun y hy => (difference _ _ _).mpr (H ⟨y,hy⟩)⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.difference
#print axioms Kasumi.Impact.Envelope.average_pos
#print axioms Kasumi.Impact.Envelope.direct_bound
#print axioms Kasumi.Impact.Envelope.direct_iff
