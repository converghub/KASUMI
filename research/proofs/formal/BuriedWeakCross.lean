import BuriedWeakParameter

noncomputable section
namespace Kasumi.BuriedWeak
open Set
open MeasureTheory
abbrev Cross := ℝ × ℝ

structure Rect where
  y₀ : ℝ
  y₁ : ℝ
  z₀ : ℝ
  z₁ : ℝ
  hy : y₀ ≤ y₁
  hz : z₀ ≤ z₁

def across (B : Rect) (f : Cross → ℝ) :=
  ∫ y in B.y₀..B.y₁, ∫ z in B.z₀..B.z₁, f (y,z)

variable (B : Rect) {f g : Cross → ℝ}

theorem across_add (hf : Continuous f) (hg : Continuous g) :
    across B (fun u => f u+g u) = across B f+across B g :=
  Rectangle.add B.hy B.hz (P:=fun y z => f (y,z)) (Q:=fun y z => g (y,z))
    hf.continuousOn hg.continuousOn

theorem across_sub (hf : Continuous f) (hg : Continuous g) :
    across B (fun u => f u-g u) = across B f-across B g := by
  have he := across_add B hf hg.neg
  simp only [Pi.neg_apply,across,intervalIntegral.integral_neg,←sub_eq_add_neg] at he
  exact he

theorem across_sum {ι : Type*} (s : Finset ι) {f : ι → Cross → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    across B (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, across B (f i) := by
  have hz (y : ℝ) (i : ι) (hi : i ∈ s) :
      IntervalIntegrable (fun z => f i (y,z)) volume B.z₀ B.z₁ :=
    ((hf i hi).comp ((continuous_const (y:=y)).prodMk continuous_id)).intervalIntegrable _ _
  have hy (i : ι) (hi : i ∈ s) :
      IntervalIntegrable (fun y => ∫ z in B.z₀..B.z₁, f i (y,z)) volume B.y₀ B.y₁ :=
    Rectangle.outer B.hy B.hz (P:=fun y z => f i (y,z)) (hf i hi).continuousOn
  simp only [across,intervalIntegral.integral_finset_sum (hz _)]
  exact intervalIntegral.integral_finset_sum hy

theorem across_cont {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {f : X → Cross → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun v => across B (f v) := by
  apply parameter (f:=fun v y => ∫ z in B.z₀..B.z₁, f v (y,z))
  apply parameter (f:=fun q : X × ℝ => fun z => f q.1 (q.2,z))
  exact hf.comp ((continuous_fst.fst).prodMk (continuous_fst.snd.prodMk continuous_snd))

theorem across_eq {f g : Cross → ℝ} (h : ∀ p, f p = g p) : across B f = across B g :=
  congrArg _ (funext h)

theorem across_nonneg (h : ∀ y ∈ Icc B.y₀ B.y₁, ∀ z ∈ Icc B.z₀ B.z₁, 0 ≤ f (y,z)) :
    0 ≤ across B f :=
  intervalIntegral.integral_nonneg B.hy fun y hy =>
    intervalIntegral.integral_nonneg B.hz (h y hy)

theorem across_zero : across B (fun _ => 0) = 0 := by
  simp [across]

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.across_add
#print axioms Kasumi.BuriedWeak.across_sub
#print axioms Kasumi.BuriedWeak.across_sum
#print axioms Kasumi.BuriedWeak.across_cont
#print axioms Kasumi.BuriedWeak.across_eq
#print axioms Kasumi.BuriedWeak.across_nonneg
#print axioms Kasumi.BuriedWeak.across_zero
