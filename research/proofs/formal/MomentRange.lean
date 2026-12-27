import MomentHorizontal

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range}

theorem collapsed (h : a.lo=a.hi) (D : Jet) (hn : 0<N) :
    extremum a N D=0 ∧ amplitude a N=0 := by
  have hc (φ : ℝ) : testSum (ringTrain a N φ).points (D 0) = N*D 0 a.lo := by
    have he : testSum (ringTrain a N φ).points (D 0)=testSum
        (ringTrain a N φ).points (fun _ => D 0 a.lo) := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      obtain ⟨hl,hh⟩ := (ringTrain a N φ).valid p hp
      exact congrArg (D 0) (le_antisymm (hh.trans_eq h.symm) hl)
    rw [he,test_constant,ring_count]
  rw [extremum,diff,hc,hc,sub_self]
  simp [amplitude,span,h,zero_pow hn.ne']

theorem point_lower (S : Train a) (k : ℕ) :
    S.points.length*a.lo^k ≤ powers S.points k := by
  rw [←test_constant,powers]
  generalize h : S.points=ys
  have hv : ∀ y∈ys, Admits a y := h ▸ S.valid
  clear h
  induction ys with
  | nil => exact le_rfl
  | cons p ys ih =>
    exact add_le_add (pow_le_pow_left₀ (by linarith only [a.strong])
      (hv p List.mem_cons_self).1 k) (ih (fun _ hy => hv _ (List.mem_cons_of_mem _ hy)))

theorem mean_lower (hp : Pair N S T) (hn : 0<N) : a.lo≤mean S := by
  rw [mean,hp.left]
  have he := point_lower S 1
  rw [hp.left,pow_one,mul_comm] at he
  exact (le_div_iff₀ (by positivity : 0<(N:ℝ))).mpr he

theorem calibrate (hn : 2≤N) (hm : |lastGap N S T|≤amplitude b N) :
    ∃ c : Range, c.lo=b.lo ∧ c.hi≤b.hi ∧ |lastGap N S T|=amplitude c N := by
  let g := fun t : ℝ => 4*(N:ℝ)*(((t-b.lo)/2)/2)^N
  have hc : Continuous g := by unfold g; fun_prop
  have h₀ : g b.lo=0 := by simp [g,zero_pow (by omega : N≠0)]
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc b.valid hc.continuousOn
    (show |lastGap N S T| ∈ Icc (g b.lo) (g b.hi) from
      ⟨h₀.trans_le (abs_nonneg _),hm⟩)
  exact ⟨⟨b.lo,u,b.strong,hu.1⟩,rfl,hu.2,he.symm⟩

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.collapsed
#print axioms Kasumi.Buried.Moment.point_lower
#print axioms Kasumi.Buried.Moment.mean_lower
#print axioms Kasumi.Buried.Moment.calibrate
