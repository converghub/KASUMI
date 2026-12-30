import ImpactDiffuseFrontShearCertificate
import ImpactDiffuseFrontShearObservation

/-!
A change in the caloric law reallocates heat and work by opposite amounts, simultaneously for
every wave pair. The observable transcript may be produced by a sheared experiment.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
variable (D : Regime) (P : Waves) (a b x : ℝ) (G : Plane → ℝ)

open Calorimetry Observation

def Split :=
  physicalInput (mesh D P) (sensor D P a b).φ = D.input*(b-a) ∧
  Flow.work (mesh D P) (loads (experiment D P) G) (sensor D P a b).φ = D.work*(b-a)-x ∧
  Calorimetry.shock (experiment D P) G (sensor D P a b).φ = D.heating*(b-a)+x

theorem split_iff : Split D P a b x G ↔ DiffuseFront.Split D a b x G := by
  rw [Split,input_same,work_same,heat_same]
  rfl

abbrev Transcript := (Plane → ℝ) → List Answer

def Ambiguous (read : Transcript) (V : Set Plane) (a b : ℝ) :=
  ∃ (H : Plane → ℝ) (d : ℝ), Observation.Probe V H ∧ 0 < d ∧
    ∀ u : ℝ, |u| < d →
      let F := vary (energy D) H u
      Common D.toMedium F ∧ (∀ p ∉ V, F =ᶠ[𝓝 p] energy D) ∧
      read F = read (energy D) ∧ ∀ Q : Waves, Split D Q a b u F

variable {D P a b} {V : Set Plane}

theorem from_base {T : Protocol (DiffuseFront.experiment D)} {read : Transcript}
    (he : ∀ F, read F = logbook T F) (h : Family T V a b) :
    Ambiguous D read V a b := by
  obtain ⟨H,d,hh,hd,hs⟩ := h
  refine ⟨H,d,hh,hd,fun u hu => ?_⟩
  obtain ⟨hg,hv,hl,hp⟩ := hs u hu
  exact ⟨common D _ hg.1.1,hv,(he _).trans (hl.trans (he _).symm),
    fun Q => (split_iff D Q a b u _).mpr hp⟩

theorem point_survey (T : Protocol (experiment D P)) (ha : a < b) (hp : windows T = []) :
    Ambiguous D (logbook T) univ a b := by
  apply from_base (transcript T)
  apply DiffuseFront.point_survey (reduce T) a b ha
  rw [reduced_windows,hp,List.map_nil]

theorem finite_survey (T : Protocol (experiment D P)) {n : ℕ} (a b : Fin n → ℝ)
    (hw : ∀ i, a i < b i)
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hk : (windows T).length < n) :
    ∃ i, Ambiguous D (logbook T) univ (a i) (b i) := by
  obtain ⟨i,h⟩ := DiffuseFront.finite_survey (reduce T) a b hw hd
    ((reduced_length T).trans_lt hk)
  exact ⟨i,from_base (transcript T) h⟩

theorem mixed_protocol (T : Protocol (experiment D P)) (y ε : ℝ) (he : 0 < ε)
    (hv : IsOpen V) (hy : hiddenState D y ∈ V) :
    ∃ l r : ℝ, y < l ∧ l < r ∧ r < y+ε ∧ arc D l r ⊆ V ∧
      Ambiguous D (logbook T) V l r := by
  obtain ⟨l,r,h₁,h₂,h₃,h₄,hp⟩ := every_neighborhood (reduce T) hv y ε hy he
  exact ⟨l,r,h₁,h₂,h₃,h₄,from_base (transcript T) hp⟩

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.split_iff
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.from_base
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.point_survey
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.finite_survey
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.mixed_protocol
