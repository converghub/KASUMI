import BuriedWeakGrid

/-! An adaptive allocation of local queries, even with non-monotone predicates, has a leaf where two indistinguishable strength profiles differ in their sums by a controlled amount. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
variable {m n s : ℕ} (a : Range) {f : Profile m → Prediction}

abbrev GridPoint (n m : ℕ) := Fin m → PackingIndex n
def assigned (v : GridPoint n m) := fun k => packPoint a n (v k)

theorem same_answer (hf : LocalBits s f) (q : Fin m → ℕ)
    (S : Fin m → Finset (PackingIndex n)) (hs : ∀ k, Rich (q k) (S k)) :
    ∃ l u : GridPoint n m, (∀ k, l k ∈ S k) ∧ (∀ k, u k ∈ S k) ∧
      f (assigned a l) = f (assigned a u) ∧
      (∑ k, (l k).val)+m*(n+1) ≤ (∑ k, (u k).val)+(∑ k, q k)+s := by
  induction hf generalizing q S with
  | done v =>
    choose l u hl hu hw using fun k => rich_span (hs k)
    refine ⟨l,u,hl,hu,rfl,?_⟩
    have he := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hw k)
    simp only [←add_assoc,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul] at he
    simpa only [add_zero,mul_add,mul_one,←add_assoc] using he
  | @ask s k test g hg ih =>
    obtain ⟨b,hb⟩ := still_rich (hs k) (fun v => test (packPoint a n v))
    let C := (S k).filter fun v => test (packPoint a n v) = b
    let W := Function.update S k C
    let q' := fun j => q j + if j=k then 1 else 0
    have hr (j : Fin m) : Rich (q' j) (W j) := by
      by_cases h : j=k
      · subst j
        simpa only [q',W,Function.update_self,if_pos rfl] using hb
      simp only [q',W,Function.update_of_ne h,if_neg h,add_zero]
      exact hs j
    have he : (∑ j, q' j) = (∑ j, q j)+1 := by simp [q',Finset.sum_add_distrib]
    obtain ⟨l,u,hl,hu,hlu,hw⟩ := ih b q' W hr
    have hh (v : GridPoint n m) (hv : ∀ j, v j ∈ W j) :
        (∀ j, v j ∈ S j) ∧ test (assigned a v k) = b := by
      have hk : v k ∈ C := by simpa only [W,Function.update_self] using hv k
      refine ⟨?_,(Finset.mem_filter.mp hk).2⟩
      intro j
      by_cases h : j=k
      · subst j
        exact (Finset.mem_filter.mp hk).1
      simpa only [W,Function.update_of_ne h] using hv j
    refine ⟨l,u,(hh l hl).1,(hh u hu).1,?_,?_⟩
    · simp only [(hh l hl).2,(hh u hu).2]
      exact hlu
    rw [he] at hw
    omega

theorem adversarial_pair (hf : LocalBits s f) (n : ℕ) :
    ∃ l u : GridPoint n m, f (assigned a l) = f (assigned a u) ∧
      (∑ k, (l k).val)+m*(n+1) ≤ (∑ k, (u k).val)+s := by
  obtain ⟨l,u,_,_,h,hw⟩ := same_answer a hf (fun _ => 0) (fun _ => Finset.univ)
    (fun _ => full_grid n)
  exact ⟨l,u,h,by simpa using hw⟩

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.same_answer
#print axioms Kasumi.BuriedWeak.adversarial_pair
