import BalancedConditioned

/-! A finite support bound from the observed first two moments, retaining multiplicities. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

theorem point (S : Train a) (x p : ℝ) (hp : p∈S.points) :
    (x-p)^2≤S.points.length*x^2-2*x*powers S.points 1+powers S.points 2 := by
  rw [←relocated_two,same_polynomial,mixedPower]
  simp only [pow_zero,one_mul]
  exact single _ (fun _ => sq_nonneg _) hp

theorem squared_sum (hs : S.points.length=N) (hn : 0<N) :
    powers S.points 1=N*mean S ∧ powers S.points 2=N*(variance S S+mean S^2) := by
  have hv : (N:ℝ)≠0 := by positivity
  constructor
  · rw [mean,hs];field_simp
  rw [variance,totalSquare,hs,sub_add_cancel]
  field_simp
  ring

theorem nonnegative (hs : S.points.length=N) (hn : 0<N) : 0≤variance S S := by
  have hv : 0≤negatives (relocated S.points (mean S)) 2 :=
    test_nonneg _ (fun _ _ => sq_nonneg _)
  obtain ⟨h₁,h₂⟩ := squared_sum hs hn
  rw [relocated_two,hs,h₁,h₂] at hv
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0<(N:ℝ))
  linarith only [hv]

theorem enclosing (hn : 2≤N) (hs : S.points.length=N) (p : ℝ) (hp : p∈S.points) :
    (p-mean S)^2≤((N:ℝ)-1)*variance S S := by
  obtain ⟨h₁,h₂⟩ := squared_sum hs (by omega)
  let z := (N*mean S-p)/(N-1)
  have he := point S z p hp
  rw [h₁,h₂,hs] at he
  have hv : 0<(N:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1<N))
  have hz : ((N:ℝ)-1)*z=N*mean S-p := mul_div_cancel₀ _ hv.ne'
  have hh : (((N:ℝ)-1)*z-(N*mean S-p))^2=0 := by rw [hz,sub_self];norm_num
  apply le_of_mul_le_mul_left _ (by positivity : 0<(N:ℝ))
  linarith only [hh,mul_le_mul_of_nonneg_left he hv.le]

theorem localize (hn : 2≤N) (hs : S.points.length=N) (p : ℝ) (hp : p∈S.points)
    (hm : mean S=midpoint b) (hv : ((N:ℝ)-1)*variance S S≤span b^2) :
    Admits b p := by
  have he := (enclosing hn hs p hp).trans hv
  rw [hm] at he
  have h₀ : 0≤span b := by unfold span;linarith only [b.valid]
  have hc : |p-midpoint b|≤span b := by
    by_contra! h
    exact not_lt_of_ge he (by simpa [sq_abs] using (pow_lt_pow_left₀ h h₀ (by decide : 2≠0)))
  rw [abs_le,midpoint,span] at hc
  exact ⟨by linarith only [hc.1],by linarith only [hc.2]⟩

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.point
#print axioms Kasumi.Buried.Moment.Balanced.squared_sum
#print axioms Kasumi.Buried.Moment.Balanced.nonnegative
#print axioms Kasumi.Buried.Moment.Balanced.enclosing
#print axioms Kasumi.Buried.Moment.Balanced.localize
