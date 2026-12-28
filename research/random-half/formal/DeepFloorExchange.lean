import DeepFloorWeights

noncomputable section
namespace Kasumi.Grid.Deep.Spread
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
variable {I : Type} [DecidableEq I] {U : Finset I} {p : ℕ} {f : I → ℝ}


abbrev Move (I : Type) := Σ _ : Finset I, I × I

def moves (U : Finset I) (p : ℕ) : Finset (Move I) :=
  (powersetCard p U).sigma fun A => A ×ˢ (U \ A)

def amount (f : I → ℝ) (A : Finset I) := ∑ i ∈ A, f i

def back (w : Move I) : Move I :=
  ⟨insert w.2.2 (w.1.erase w.2.1), w.2.2,w.2.1⟩

variable {w : Move I}

theorem revert_move (hw : w ∈ moves U p) :
    back w ∈ moves U p ∧ back (back w) = w ∧
    amount f (back w).1 = amount f w.1 - (f w.2.1-f w.2.2) := by
  obtain ⟨A,i,j⟩ := w
  simp only [moves,mem_sigma,mem_powersetCard,mem_product,mem_sdiff] at hw ⊢
  obtain ⟨⟨ha,hc⟩,hi,hj,hn⟩ := hw
  have h0 : j ≠ i := by rintro rfl; contradiction
  have h1 : j ∉ A.erase i := by simp [hn]
  have h2 : 0 < A.card := card_pos.mpr ⟨_,hi⟩
  refine ⟨⟨⟨insert_subset hj ((erase_subset _ _).trans ha),?_⟩,?_,ha hi,?_⟩,?_,?_⟩
  · rw [back,card_insert_of_not_mem h1,card_erase_of_mem hi]
    omega
  · exact mem_insert_self ..
  · simp [back,Ne.symm h0]
  · simp only [back,erase_insert h1,insert_erase hi]
  rw [amount,back,sum_insert h1,sum_erase_eq_sub hi,amount]
  ring

theorem invert (U : Finset I) (p : ℕ) (g : Move I → ℝ) :
    ∑ w ∈ moves U p, g (back w) = ∑ w ∈ moves U p, g w := by
  have h (w) (hw : w ∈ moves U p) := revert_move (f:=fun _ => 0) hw
  exact sum_bij' (fun w _ => back w) (fun w _ => back w)
    (fun w hw => (h w hw).1) (fun w hw => (h w hw).1)
    (fun w hw => (h w hw).2.1) (fun w hw => (h w hw).2.1) (fun _ _ => rfl)

theorem count_moves (U : Finset I) (p : ℕ) (g : Move I → ℝ) :
    ∑ w ∈ moves U p, g w = mass U p (fun A => ∑ i ∈ A, ∑ j ∈ U \ A, g ⟨A,i,j⟩) := by
  simp only [moves,mass,sum_sigma,sum_product]


end Kasumi.Grid.Deep.Spread
#print axioms Kasumi.Grid.Deep.Spread.revert_move
#print axioms Kasumi.Grid.Deep.Spread.invert
#print axioms Kasumi.Grid.Deep.Spread.count_moves
