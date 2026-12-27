import MedianCost

/-! A three-input comparator network. The reported median alone retains the given per-entry tolerance on the true median. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Median
open Set Optic
variable {l t r d u v w x y z a b c s q h B : ℝ} {m j i : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}

def middle {K : Type} [LinearOrder K] (x y z : K) :=
  min (max x y) (max (min x y) z)

def middleOf {K : Type} [LinearOrder K] [Zero K] : List K → K
  | [x,y,z] => middle x y z
  | _ => 0

theorem middle_stable (h₁ : |x-u|≤d) (h₂ : |y-v|≤d) (h₃ : |z-w|≤d) :
    |middle x y z-middle u v w|≤d := by
  unfold middle
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
  · exact (abs_max_sub_max_le_max ..).trans (max_le h₁ h₂)
  exact (abs_max_sub_max_le_max ..).trans
    (max_le ((abs_min_sub_min_le_max ..).trans (max_le h₁ h₂)) h₃)

theorem middle_ordered (h₁ : x≤y) (h₂ : y≤z) : middle x y z=y := by
  rw [middle,max_eq_right h₁,min_eq_left h₁,max_eq_right (h₁.trans h₂),min_eq_left h₂]

theorem sort_pair (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
    (hz : z∈Icc (0:ℝ) 1) (h : x≤y) :
    ∃ l r, 0≤l ∧ l≤middle x y z ∧ middle x y z≤r ∧ r≤1 ∧
      ∀ n : ℕ, l^n+(middle x y z)^n+r^n=x^n+y^n+z^n := by
  rcases le_total y z with ht|ht
  · rw [middle_ordered h ht]
    exact ⟨x,z,hx.1,h,ht,hz.2,fun _ => rfl⟩
  rw [middle,max_eq_right h,min_eq_left h,min_eq_right (max_le h ht)]
  rcases le_total x z with hu|hu
  · rw [max_eq_right hu]
    exact ⟨x,y,hx.1,hu,ht,hy.2,fun _ => by ring⟩
  rw [max_eq_left hu]
  exact ⟨z,y,hz.1,hu,h,hy.2,fun _ => by ring⟩

theorem sort (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    ∃ l r, 0≤l ∧ l≤middle x y z ∧ middle x y z≤r ∧ r≤1 ∧
      ∀ n : ℕ, l^n+(middle x y z)^n+r^n=x^n+y^n+z^n := by
  rcases le_total x y with h|h
  · exact sort_pair hx hy hz h
  obtain ⟨l,r,h₀,h₁,h₂,h₃,h₄⟩ := sort_pair hy hx hz h
  rw [show middle x y z=middle y x z by rw [middle,middle,max_comm x y,min_comm x y]]
  exact ⟨l,r,h₀,h₁,h₂,h₃,fun n => by rw [h₄ n,add_comm (y^n)]⟩

def Carries (d : ℝ) (U : List ℝ) (v : ℝ) :=
  U.length=3 ∧ (∀ x∈U, x∈Icc (0:ℝ) 1) ∧ |middleOf U-v|≤d

theorem compress (hl : U.length=3) (he : Lobe.measured d U V) :
    Carries d U (middleOf V) := by
  have hv : V.length=3 := (List.Forall₂.length_eq he).symm.trans hl
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp hl
  obtain ⟨u,v,w,rfl⟩ := List.length_eq_three.mp hv
  rw [Lobe.measured,List.forall₂_cons,List.forall₂_cons,List.forall₂_cons] at he
  obtain ⟨⟨hx,_,h₁⟩,⟨hy,_,h₂⟩,⟨hz,_,h₃⟩,_⟩ := he
  exact ⟨rfl,by simp;exact ⟨hx,hy,hz⟩,middle_stable h₁ h₂ h₃⟩

end Kasumi.Buried.Moment.Higher.Median
#print axioms Kasumi.Buried.Moment.Higher.Median.middle_stable
#print axioms Kasumi.Buried.Moment.Higher.Median.middle_ordered
#print axioms Kasumi.Buried.Moment.Higher.Median.sort_pair
#print axioms Kasumi.Buried.Moment.Higher.Median.sort
#print axioms Kasumi.Buried.Moment.Higher.Median.compress
