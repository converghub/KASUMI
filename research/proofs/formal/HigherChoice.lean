import HigherWitness

/-! With adversarial box noise the full family is only as effective in the uniform worst case as the most informative single sensor. Infinite families give an infimum. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {F : ι → Jet} {U : Set (ι → ℝ)} {e : ι → ℝ}

variable (h : ∀ i, Probe a N (F i)) (hn : 2≤N) (he : ∀ i, 0≤e i)
include h hn he

theorem intervals (hv : Admits a v) :
    v≤radiusPoint a N F (box e) ↔ ∀ i, v≤limit a N (F i) (e i) := by
  rw [←allowed h hn (box_noise he) hv]
  change (∀ i, |arc a N (F i) v/2|≤e i) ↔ _
  refine forall_congr' fun i => ?_
  rw [abs_of_nonneg (div_nonneg (arc_nonneg (h i).toResponse hn hv) (by norm_num)),
    div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm (e i),below (h i).toResponse hn (he i) hv]

theorem restriction (i : ι) : radiusPoint a N F (box e)≤limit a N (F i) (e i) :=
  (intervals h hn he (greatest h hn (box_noise he)).1.1).mp le_rfl i

theorem glb [Nonempty ι] : IsGLB (Set.range fun i => limit a N (F i) (e i))
    (radiusPoint a N F (box e)) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact restriction h hn he i
  intro r hr
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hr' : ∀ j, r≤limit a N (F j) (e j) := fun j => hr ⟨j,rfl⟩
  rcases le_total r a.lo with h₁|h₁
  · exact h₁.trans (greatest h hn (box_noise he)).1.1.1
  exact (intervals h hn he ⟨h₁,(hr' i).trans (maximum (h i).toResponse hn (he i)).1.1.2⟩).mpr hr'

theorem champion [Finite ι] [Nonempty ι] :
    ∃ i, radiusPoint a N F (box e)=limit a N (F i) (e i) := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => limit a N (F j) (e j)) Finset.univ_nonempty
  refine ⟨i,le_antisymm (restriction h hn he i) ((glb h hn he).2 ?_)⟩
  rintro _ ⟨j,rfl⟩
  exact hi j (Finset.mem_univ j)

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.intervals
#print axioms Kasumi.Buried.Moment.Higher.restriction
#print axioms Kasumi.Buried.Moment.Higher.glb
#print axioms Kasumi.Buried.Moment.Higher.champion
