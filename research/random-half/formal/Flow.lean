import Goals

/-! For a cut goal, calibrated labels can only be zero or one.
Consequently the general certificate reduces to one binary cut. -/
noncomputable section
namespace Kasumi
open OrderLaw.Oracle (value)
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

private def bit (A : Finset V) (i : V) : ℝ := if i ∈ A then 1 else 0

private theorem binary_cost (G : Net V E) (A B : Finset V) (err : V → ℝ) :
    objective G (bit A) (bit B) err = price G A B err := by
  unfold objective price variation cut
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hs : G.src e ∈ B <;> by_cases ht : G.dst e ∈ B <;> simp [bit,hs,ht]
  · rw [← Finset.univ_inter (diff A B),← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hs : i ∈ A <;> by_cases ht : i ∈ B <;> simp [bit,mem_diff,hs,ht]

theorem blind_flux (G : Net V E) (A S : Finset V) (err : V → ℝ) (he : ∀ v, 0 ≤ err v) :
    ∃ (B : Finset V) (f : E → ℝ), diff A B ⊆ S ∧ Fits G f ∧
      (∀ i ∈ S, |div G f i| ≤ err i) ∧ total A (div G f) = price G A B err := by
  obtain ⟨u,f,hu,hs,hf,hz,ht⟩ := calibration G (bit A) S err he
  let B := Finset.univ.filter (fun i => u i = 1)
  have h : u = bit B := by
    funext i
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hu i)
    simp only [bit,B,Finset.mem_filter,Finset.mem_univ,true_and,← hj]
    by_cases hm : j ∈ A <;> simp [bit,hm]
  rw [h] at hs ht
  refine ⟨B,f,?_,hf,hz,?_⟩
  · intro i hi
    apply hs
    rw [edit,Finset.mem_filter]
    refine ⟨Finset.mem_univ i,?_⟩
    rcases mem_diff.mp hi with ⟨ha,hb⟩|⟨hb,ha⟩ <;> simp [bit,ha,hb]
  · rw [← binary_cost,← ht.exact]
    simp only [value,bit,ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter,total]

end Kasumi
#print axioms Kasumi.blind_flux
