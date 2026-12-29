import ImpactEnvelopeIndices

/-! A finite caloric table with strictly positive pressure and temperature. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace


structure Reading where
  τ : ℝ
  s : ℝ
  U : ℝ
  P : ℝ
  T : ℝ

def site (a : Reading) := pair a.τ a.s
def gradient (a : Reading) := slope a.P a.T
def supportPlane (a : Reading) (τ s : ℝ) :=
  a.U - a.P*(τ - a.τ) + a.T*(s - a.s)

variable {ι : Type*} {A : ι → Reading} {F : Plane → ℝ}

def Valid (A : ι → Reading) :=
  (∀ i, 0 < (A i).τ ∧ 0 < (A i).P ∧ 0 < (A i).T) ∧
  ∀ i j, i ≠ j → supportPlane (A i) (A j).τ (A j).s < (A j).U

def Reads (A : ι → Reading) (F : Plane → ℝ) :=
  ∀ i, F (site (A i)) = (A i).U ∧ fderiv ℝ F (site (A i)) = gradient (A i)

theorem supports (a : Reading) (x : Plane) :
    a.U + gradient a (x - site a) = supportPlane a (x 0) (x 1) := by
  rw [gradient, slope_apply, PiLp.sub_apply, PiLp.sub_apply,site,fst,snd,supportPlane]
  ring

theorem tangent_reading (h : Reads A F) (i : ι) (x : Plane) :
    tangent F (site (A i)) x = supportPlane (A i) (x 0) (x 1) := by
  rw [tangent,(h i).1,(h i).2,supports]

theorem separated_table {g : ι → Plane → ℝ} (hv : Valid A)
    (h : ∀ i, g i (site (A i)) = (A i).U ∧
      fderiv ℝ (g i) (site (A i)) = gradient (A i)) :
    Separated (site ∘ A) g := by
  intro i j hij
  rw [Function.comp_apply,Function.comp_apply,tangent,(h i).1,(h i).2,(h j).1,supports]
  exact hv.2 i j hij

theorem fill_table [Finite ι] [Nonempty ι] (h : Valid A) :
    ∃ F, Good cone F ∧ Reads A F := by
  choose g hG he hd using fun i => jet cone_open (site (A i)) (A i).U
    ((slope_mem _ _).mpr (h.1 i).2)
  have ha := separated_table (g := g) h (fun i => ⟨he i,hd i⟩)
  obtain ⟨F,hF,hf⟩ := interpolate cone_open cone_convex
    (fun i => Eventually.of_forall (hG i)) ha
  exact ⟨F,hF,fun i => ⟨(hf i).eq_of_nhds.trans (he i),(hf i).fderiv_eq.trans (hd i)⟩⟩

theorem table_iff [Finite ι] [Nonempty ι] (hp : ∀ i, site (A i) ∈ positive)
    (hin : Function.Injective (site ∘ A)) :
    (∃ F, Stable F ∧ Reads A F) ↔ Valid A := by
  constructor
  · rintro ⟨F,hF,h⟩
    constructor
    · intro i
      have hg := (hF _ (hp i)).gradient
      rw [(h i).2] at hg
      exact ⟨hp i,(slope_mem _ _).mp hg⟩
    · intro i j hij
      have hc := strict_support positive_convex hF (hp i) (hp j) (hin.ne hij)
      rw [tangent_reading h,(h j).1] at hc
      exact hc
  · intro h
    obtain ⟨F,hF,he⟩ := fill_table h
    exact ⟨F,fun y _ => hF y,he⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.supports
#print axioms Kasumi.Impact.Envelope.tangent_reading
#print axioms Kasumi.Impact.Envelope.separated_table
#print axioms Kasumi.Impact.Envelope.fill_table
#print axioms Kasumi.Impact.Envelope.table_iff
