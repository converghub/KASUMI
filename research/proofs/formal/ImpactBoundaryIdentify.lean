import ImpactBoundaryObservable

/-! Exact set of eight-channel vectors compatible with exterior data.
The ambiguity is one-dimensional and occurs only in entries 2 and 4.
Those are precisely the two entries separated by the seam trace. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Film Set

def Compatible (x y : Fin 8 → ℝ) : Prop :=
  0 < x 2 ∧ 0 < x 4 ∧ x 2 + x 4 = y 2 + y 4 ∧
    ∀ j, j ≠ 2 → j ≠ 4 → x j = y j

variable (d : Setup) {S : Stack} (w : Window S) {e : Setup}
  {A B f g : ℝ} {N : ℕ} (h : S.Oriented) (hn : 0 < N)
  (ha : A ∈ Icc 0 (Hybrid.initialSpace w)) (hb : B ∈ Icc 0 (Hybrid.finalSpace w))
  (hf : f ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1)
include h hn ha hb hf hg

theorem compatibility (hw : WallAgreement d w e)
    (hr : Hybrid.reading e w A B f g N = Hybrid.reading d w A B f g N) :
    Compatible (Hybrid.channels e w A B f g N) (Hybrid.channels d w A B f g N) := by
  let x := Hybrid.channels e w A B f g N
  let y := Hybrid.channels d w A B f g N
  have hu := ((wall_iff d w e).mp hw).1
  have hd : drift e w.start = drift d w.start :=
    (sq_eq_sq₀ (drift_pos e _).le (drift_pos d _).le).mp hu
  have ht : x 2 + x 4 = y 2 + y 4 := wall_sum d w e h hw
  have hq (j : Fin 8) (j₂ : j ≠ 2) (j₃ : j ≠ 3) (j₄ : j ≠ 4) : x j = y j := by
    rw [show x = _ from vector_eq e w h hn ha hb hf hg 1,
      show y = _ from vector_eq d w h hn ha hb hf hg 1,hd]
    fin_cases j <;> first | rfl | contradiction
  have he := Hybrid.balance e w h hn A B f g
  have hs : (∑ j, x j) = ∑ j, y j :=
    he.1.trans (hr.trans (Hybrid.balance d w h hn A B f g).1.symm)
  rw [Fin.sum_univ_eight,Fin.sum_univ_eight] at hs
  refine ⟨(he.2.1 2).2,(he.2.1 4).2,ht,?_⟩
  intro j j₂ j₄
  by_cases j₃ : j = 3
  · subst j
    change x 3 = y 3
    linarith only [hs,ht,hq 0 (by decide) (by decide) (by decide),
      hq 1 (by decide) (by decide) (by decide),hq 5 (by decide) (by decide) (by decide),
      hq 6 (by decide) (by decide) (by decide),hq 7 (by decide) (by decide) (by decide)]
  exact hq j j₂ j₃ j₄

theorem exterior_vectors (x : Fin 8 → ℝ) :
    (∃ e, Observed d w e A B f g N ∧ Hybrid.channels e w A B f g N = x) ↔
      Compatible x (Hybrid.channels d w A B f g N) := by
  constructor
  · rintro ⟨a,ho,rfl⟩
    exact compatibility d w h hn ha hb hf hg ho.1 ho.2.2.2.2.2
  rintro ⟨hl,hr,ht,hq⟩
  have hv : x 2 ∈ Ioo 0 (Solution.heating d w ones 2 + Solution.heating d w ones 4) :=
    ⟨hl,(lt_add_of_pos_right (x 2) hr).trans_eq ht⟩
  rw [←viscous_range d w h hn ha hb hf hg] at hv
  obtain ⟨a,ho,hv⟩ := hv
  obtain ⟨_,_,hs,he⟩ := compatibility d w h hn ha hb hf hg ho.1 ho.2.2.2.2.2
  refine ⟨a,ho,?_⟩
  funext j
  have hp : Hybrid.channels a w A B f g N 2 = x 2 := hv
  by_cases h₂ : j = 2
  · exact h₂.symm ▸ hp
  by_cases h₄ : j = 4
  · subst j
    rw [hp] at hs
    exact add_left_cancel (hs.trans ht.symm)
  exact (he j h₂ h₄).trans (hq j h₂ h₄).symm

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.compatibility
#print axioms Kasumi.Impact.Boundary.exterior_vectors
