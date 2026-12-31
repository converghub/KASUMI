import ImpactEnvelopeGlue
import ImpactEnvelopeSlope

/-! Exact finite interpolation of stable smooth germs with a gradient constraint. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {K : Set (Dual E)} {f g : E → ℝ} {p : E}

variable {ι : Type*} [Finite ι] {x : ι → E} {fns : ι → E → ℝ}


def Agrees (x : ι → E) (fns : ι → E → ℝ) (F : E → ℝ) :=
  ∀ i, F =ᶠ[𝓝 (x i)] fns i

omit [Finite ι] in
theorem necessary {D : Set E} (hd : Convex ℝ D) (hx : ∀ i, x i ∈ D)
    (hin : Function.Injective x)
    (hf : ∀ y ∈ D, GoodAt K f y) (he : Agrees x fns f) : Separated x fns := by
  intro i j hij
  rw [← tangent_congr (he i), ← (he j).eq_of_nhds]
  exact strict_support hd hf (hx i) (hx j) (hin.ne hij)

theorem interpolate [Nonempty ι] (ho : IsOpen K) (hc : Convex ℝ K)
    (hf : ∀ i, Germ K (fns i) (x i)) (hs : Separated x fns) :
    ∃ F, Good K F ∧ Agrees x fns F := by
  letI := Fintype.ofFinite ι
  obtain ⟨F, hF, H⟩ := glue ho hc hf hs Finset.univ Finset.univ_nonempty
  exact ⟨F, hF, fun i => (H i).1 (Finset.mem_univ i)⟩

omit [Finite ι] in
theorem original_germ (hf : Good K f) (he : Agrees x fns f) (i : ι) :
    Germ K (fns i) (x i) := by
  filter_upwards [(he i).symm.eventuallyEq_nhds] with y hy
  exact local_congr (hf y) hy

theorem criterion [Nonempty ι] (ho : IsOpen K) (hc : Convex ℝ K)
    (hin : Function.Injective x) :
    (∃ F, Good K F ∧ Agrees x fns F) ↔
    (∀ i, Germ K (fns i) (x i)) ∧ Separated x fns := by
  constructor
  · rintro ⟨f, hf, he⟩
    exact ⟨original_germ hf he, necessary (convex_univ) (fun _ => mem_univ _)
      hin (fun y _ => hf y) he⟩
  · rintro ⟨hf, hs⟩
    exact interpolate ho hc hf hs

theorem extend_domain [Nonempty ι] (ho : IsOpen K) (hc : Convex ℝ K)
    {D : Set E} (hd : Convex ℝ D) (hD : IsOpen D) (hx : ∀ i, x i ∈ D)
    (hin : Function.Injective x) :
    (∃ F, (∀ y ∈ D, GoodAt K F y) ∧ Agrees x fns F) ↔
    ∃ F, Good K F ∧ Agrees x fns F := by
  constructor
  · rintro ⟨f, hf, he⟩
    apply interpolate ho hc _ (necessary hd hx hin hf he)
    intro i
    filter_upwards [hD.mem_nhds (hx i), (he i).symm.eventuallyEq_nhds] with y hy ht
    exact local_congr (hf y hy) ht
  · rintro ⟨f, hf, he⟩
    exact ⟨f, fun y _ => hf y, he⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.necessary
#print axioms Kasumi.Impact.Envelope.interpolate
#print axioms Kasumi.Impact.Envelope.original_germ
#print axioms Kasumi.Impact.Envelope.criterion
#print axioms Kasumi.Impact.Envelope.extend_domain
