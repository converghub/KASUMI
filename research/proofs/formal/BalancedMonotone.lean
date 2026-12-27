import BalancedLocked

noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

theorem test_nonneg (xs : List ℝ) (h : ∀ p∈xs, 0≤f p) : 0≤testSum xs f := by
  apply List.sum_nonneg
  intro y hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
  exact h p hp

theorem single (xs : List ℝ) (h : ∀ p, 0≤f p) (hx : x∈xs) : f x≤testSum xs f := by
  apply List.single_le_sum _ (f x) (List.mem_map_of_mem hx)
  intro y hy
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hy
  exact h p

theorem force_add (S : Train a) (q : ℝ) (f g : ℝ → ℝ) :
    force S q (fun p => f p+g p)=force S q f+force S q g := by
  simp only [force,add_div,test_add]

theorem force_scale (S : Train a) (q : ℝ) (t : ℝ) (f : ℝ → ℝ) :
    force S q (fun p => t*f p)=t*force S q f := by
  simp only [force,mul_div_assoc,test_scale]

theorem force_neg (S : Train a) (q : ℝ) (f : ℝ → ℝ) :
    force S q (fun p => -f p)= -force S q f := by
  simpa using force_scale S q (-1) f

theorem centered (hs : Free S q) (f : ℝ → ℝ) (k : ℝ) :
    force S q (fun p => f p-k)=force S q f := by
  have hc : force S q (fun _ => -k)=0 := by
    simpa only [mul_one,hs.cancel,mul_zero] using force_scale S q (-k) (fun _ => 1)
  rw [show (fun p => f p-k)=(fun p => f p+ -k) from rfl,force_add,hc,add_zero]

theorem positive (hs : Free S q) (hf : Monotone f) : 0≤force S q f := by
  rw [←centered hs f (f q)]
  apply test_nonneg
  intro p _
  rcases le_total p q with h|h
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr h)
  exact div_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr h)

theorem force_twice (hs : Free S q) :
    force S q (fun p => 2*p) = 2*S.points.length := by
  have hv := force_next hs 0
  simp only [Nat.zero_add,pow_zero,pow_one,hs.cancel,mul_zero,add_zero,zero_power] at hv
  rw [force_scale,hv]

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.test_nonneg
#print axioms Kasumi.Buried.Moment.Balanced.single
#print axioms Kasumi.Buried.Moment.Balanced.force_add
#print axioms Kasumi.Buried.Moment.Balanced.force_scale
#print axioms Kasumi.Buried.Moment.Balanced.force_neg
#print axioms Kasumi.Buried.Moment.Balanced.centered
#print axioms Kasumi.Buried.Moment.Balanced.positive
#print axioms Kasumi.Buried.Moment.Balanced.force_twice
