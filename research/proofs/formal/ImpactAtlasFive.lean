import ImpactAtlasHeat

/-! The caloric identity for any single observation weight, including
signed weights. Nonnegative tests give five nonnegative readings. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Flow
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine

variable {I : Type} [Fintype I]

def component (p : Mesh I) (V : State I → Scalar) := volumeTerm (bulk p V)
def work (p : Mesh I) (J : Loads I) (φ : Scalar) :=
  component p compression φ + surface p (pressure J) φ
def heats (p : Mesh I) (J : Loads I) (φ : Scalar) : Fin 5 → ℝ :=
  ![surface p (front J) φ,component p drag φ,component p fluid φ,
    component p solid φ,surface p (sliding J) φ]

def observed (p : Mesh I) (φ : Scalar) := -(∫ x, Wedge.work φ (readout p current) x)

variable {p : Mesh I} {J : Loads I} {A : Set X} {φ : Scalar}

theorem volume_sum (hm : MeasurableHeat p J) (hp : Nice φ) (hc : HasCompactSupport φ) :
    volumeTerm (bulk p volumeHeat) φ =
      component p compression φ + component p drag φ + component p fluid φ +
        component p solid φ := by
  have a := volume_able (select_nice hm.compression) hp hc
  have b := volume_able (select_nice hm.drag) hp hc
  have c := volume_able (select_nice hm.fluid) hp hc
  have d := volume_able (select_nice hm.solid) hp hc
  simp only [component,volumeTerm,bulk,volumeHeat,add_mul]
  erw [integral_add ((a.add b).add c) d,integral_add (a.add b) c,integral_add a b]

theorem five_terms (hm : MeasurableHeat p J) (hp : Nice φ) (hc : HasCompactSupport φ) :
    account volumeHeat (faceHeat J) p φ = work p J φ + ∑ j, heats p J φ j := by
  rw [decompose (volume_regular hm) _ hp hc,volume_sum hm hp hc]
  unfold faceHeat
  rw [surface_add (regular_add hm.pressure hm.front) hm.slip hp hc,
    surface_add hm.pressure hm.front hp hc]
  simp [work,heats,Fin.sum_univ_succ]
  ring

omit [Fintype I] in
theorem component_nonneg {V : State I → Scalar}
    (hs : Function.support φ ⊆ A) (hn : 0 ≤ φ) (h : OnBulk (fun m x => 0 ≤ V m x) p A) :
    0 ≤ component p V φ := by
  apply integral_nonneg_of_ae
  filter_upwards [h] with x hx
  by_cases he : x ∈ A
  · exact mul_nonneg (hx he) (hn x)
  simp [if_outside hs he]

theorem five_nonneg (h : CoupledLaw p J A) (hs : Function.support φ ⊆ A) (hn : 0 ≤ φ) :
    ∀ i, 0 ≤ heats p J φ i := by
  intro i
  fin_cases i
  · exact surface_pos (F := front J) (edges_mono h.2 (fun _ he =>
      (joint_heat he).2.1)) hs hn
  · exact component_nonneg (V := drag) hs hn
      (h.1.mono fun _ hx ha => (mixture_rate (hx ha).1).2.1)
  · exact component_nonneg (V := fluid) hs hn
      (h.1.mono fun _ hx ha => (mixture_rate (hx ha).1).2.2.1)
  · exact component_nonneg (V := solid) hs hn
      (h.1.mono fun _ hx ha => (mixture_rate (hx ha).1).2.2.2)
  exact surface_pos (F := sliding J) (edges_mono h.2 (fun _ he =>
    (joint_heat he).2.2)) hs hn

theorem five (hc : SmoothFlux p) (h : CoupledLaw p J A)
    (hm : MeasurableHeat p J) (hp : Test φ) (hs : Function.support φ ⊆ A) :
    observed p φ - work p J φ = ∑ i, heats p J φ i := by
  have a := heat_balance hc h hp hs
  rw [five_terms hm (nice hp.smooth.continuous) hp.cpt] at a
  unfold observed
  linarith only [a]

end Kasumi.Impact.Atlas.Flow
#print axioms Kasumi.Impact.Atlas.Flow.volume_sum
#print axioms Kasumi.Impact.Atlas.Flow.five_terms
#print axioms Kasumi.Impact.Atlas.Flow.component_nonneg
#print axioms Kasumi.Impact.Atlas.Flow.five_nonneg
#print axioms Kasumi.Impact.Atlas.Flow.five
