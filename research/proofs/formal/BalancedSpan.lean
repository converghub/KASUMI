import BalancedForce

noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

theorem span_witness (hn : 2≤N) (hp : Pair N S T) (ho : 0<orientation S T N)
    (hw : (allNodes S T).card≤N+1) :
    ∃ c : Range, c.lo<c.hi ∧ S.points.Perm (ringTrain c N 0).points ∧
      T.points.Perm (ringTrain c N Real.pi).points := by
  have hg := (signed_equiv hn hp).1.mp ho
  obtain ⟨u,hu,_,hmax⟩ := peak hp.left hp.right hg
  let U := allNodes S T
  have hu' : u∈U := List.mem_toFinset.mpr hu
  obtain ⟨l,hl,hmin⟩ := U.exists_min_image id ⟨u,hu'⟩
  have hlo : Admits a l := (List.mem_append.mp (List.mem_toFinset.mp hl)).elim (S.valid _) (T.valid _)
  have hle : l≤u := hmin _ hu'
  let c : Range := ⟨l,u,strong hlo,hle⟩
  have he : ∀ z∈S.points++T.points, Admits c z :=
    fun z hz => ⟨hmin _ (List.mem_toFinset.mpr hz),hmax _ hz⟩
  let A : Train c := ⟨S.points,fun _ hz => he _ (List.mem_append_left _ hz)⟩
  let B : Train c := ⟨T.points,fun _ hz => he _ (List.mem_append_right _ hz)⟩
  have hp' : Pair N A B := ⟨hp.left,hp.right,hp.matches'⟩
  have hg' : inverse B < inverse A := hg
  have hcu : l<u := by
    obtain ⟨z,hz,hm⟩ := nonconstant_pair hp'.left hp'.right hg'
    exact hm.trans_le (hmax _ hz)
  have hv : small (N-1) A B := by
    refine ⟨(U.erase u).erase l,?_,?_⟩
    · rw [card_erase_of_mem (mem_erase.mpr ⟨hcu.ne,hl⟩),card_erase_of_mem hu']
      change U.card≤N+1 at hw
      omega
    intro z hz h
    exact mem_erase.mpr ⟨h.1.ne',mem_erase.mpr ⟨h.2.ne,List.mem_toFinset.mpr hz⟩⟩
  obtain ⟨h₁,h₂⟩ := ring_case hcu hn hp' hg' hv
  exact ⟨c,hcu,perm_of_eq h₁,perm_of_eq h₂⟩

theorem same_range (hn : 2≤N) (ha : amplitude a N=amplitude b N) (hm : midpoint a=midpoint b) :
    a=b := by
  have hn' : 0<4*(N:ℝ) := by positivity
  have hu := sub_nonneg.mpr a.valid
  have hv := sub_nonneg.mpr b.valid
  rw [amplitude,amplitude,span,span] at ha
  have he := mul_left_cancel₀ hn'.ne' ha
  have hs : ((a.hi-a.lo)/2)/2=((b.hi-b.lo)/2)/2 :=
    by
      rcases lt_trichotomy ((a.hi-a.lo)/2/2) ((b.hi-b.lo)/2/2) with h|h|h
      · exact ((pow_lt_pow_left₀ h (by positivity) (by omega : N≠0)).ne he).elim
      · exact h
      exact ((pow_lt_pow_left₀ h (by positivity) (by omega : N≠0)).ne he.symm).elim
  unfold midpoint at hm
  have hl : a.lo=b.lo := by linarith only [hs,hm]
  have hh : a.hi=b.hi := by linarith only [hs,hm]
  cases a;cases b
  simp_all

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.span_witness
#print axioms Kasumi.Buried.Moment.Balanced.same_range
