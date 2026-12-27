import InteractionGridImage

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

open BuriedFV (lower_admits upper_admits copies copied_sum)
variable {l h q r : ℝ} {k m N : ℕ}

theorem rate_transfer (hp : Admits a p) (hq : Admits a q)
    (hl : Admits a l) (hr : Admits a r) (h₁ : l ≤ p) (h₂ : l ≤ q) (hs : l+r=p+q) :
    rate p+rate q ≤ rate l+rate r := by
  have hw : (l+3)*(r+3) ≤ (p+3)*(q+3) := by
    have he := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
    linear_combination (l+3)*hs+he
  have hp' := Buried.positive hp
  have hq' := Buried.positive hq
  have hl' := Buried.positive hl
  have hr' := Buried.positive hr
  have hu := div_le_div_of_nonneg_left (show 0 ≤ 16*(l+r+6) by positivity)
    (show 0 < (l+3)*(r+3) by positivity) hw
  have he {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      16/(x+3)+16/(y+3) = 16*(x+y+6)/((x+3)*(y+3)) := by field_simp;ring
  rw [Buried.rate_form hp,Buried.rate_form hq,Buried.rate_form hl,Buried.rate_form hr]
  have hh := he hp' hq'
  rw [←hs] at hh
  linarith only [he hl' hr',hh,hs,hu]

theorem transfer_end (hp : Admits a p) (hq : Admits a q) :
    ∃ r, Admits a r ∧
    ((a.lo+r=p+q ∧ rate p+rate q ≤ rate a.lo+rate r) ∨
     (a.hi+r=p+q ∧ rate p+rate q ≤ rate a.hi+rate r)) := by
  rcases le_total (p+q) (a.lo+a.hi) with h|h
  · let r := p+q-a.lo
    have hr : Admits a r := by unfold r;constructor <;> linarith only [h,hp.1,hq.1]
    have he : a.lo+r=p+q := by unfold r;ring
    exact ⟨r,hr,Or.inl ⟨he,rate_transfer hp hq (lower_admits a) hr hp.1 hq.1 he⟩⟩
  let r := p+q-a.hi
  have hr : Admits a r := by unfold r;constructor <;> linarith only [h,hp.2,hq.2]
  refine ⟨r,hr,Or.inr ⟨by unfold r;ring,?_⟩⟩
  rw [add_comm (rate a.hi)]
  exact rate_transfer hp hq hr (upper_admits a)
    (by unfold r;linarith only [hq.2]) (by unfold r;linarith only [hp.2]) (by unfold r;ring)

def reducedTotal (a : Range) (k m : ℕ) (r : ℝ) (f : ℝ → ℝ) := k*f a.hi+m*f a.lo+f r

theorem concentrate (xs : List ℝ) (hv : ∀ x ∈ xs, Admits a x) (hn : 0 < xs.length) :
    ∃ k m : ℕ, ∃ r, Admits a r ∧ xs.length=k+m+1 ∧
      Buried.powers xs 1 = reducedTotal a k m r id ∧
      Buried.testSum xs rate ≤ reducedTotal a k m r rate := by
  induction xs with
  | nil => simp at hn
  | cons p xs ih =>
    have hp := hv p List.mem_cons_self
    rcases Nat.eq_zero_or_pos xs.length with h|h
    · have he := List.length_eq_zero_iff.mp h
      subst xs
      exact ⟨0,0,p,hp,by simp [Buried.powers,Buried.testSum,reducedTotal]⟩
    obtain ⟨i,j,q,hq,hn',hs,ht⟩ := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) h
    obtain ⟨r,hr,he⟩ := transfer_end hp hq
    simp only [Buried.powers,Buried.testSum,reducedTotal,id_eq,pow_one] at hs ht
    rcases he with ⟨he,hb⟩|⟨he,hb⟩
    · refine ⟨i,j+1,r,hr,by simp only [List.length_cons]; omega,?_⟩
      simp only [Buried.powers,Buried.testSum,reducedTotal,List.map_cons,List.sum_cons,
        id_eq,pow_one,Nat.cast_add,Nat.cast_one]
      constructor <;> linarith only [hs,ht,he,hb]
    refine ⟨i+1,j,r,hr,by simp only [List.length_cons]; omega,?_⟩
    simp only [Buried.powers,Buried.testSum,reducedTotal,List.map_cons,List.sum_cons,
      id_eq,pow_one,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith only [hs,ht,he,hb]

end Kasumi.Interaction
#print axioms Kasumi.Interaction.rate_transfer
#print axioms Kasumi.Interaction.transfer_end
#print axioms Kasumi.Interaction.concentrate
