import ImpactConeCast

/-! One-sided systems, improving directions and the scaled weak bound. Scaling by t allows a homogeneous certificate without dividing by a possibly zero coordinate. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : J → I → K} {b v : I → K} {u d x z : J → K} {t B : K}


def Rows (A : J → I → K) (b : I → K) (x : J → K) :=
  ∀ i, act univ A x i ≤ b i

def Supports (A : J → I → K) (u : J → K) (v : I → K) :=
  (∀ i, 0 ≤ v i) ∧ ∀ j, u j ≤ pair v (A j)

def Ray (A : J → I → K) (u z : J → K) :=
  (∀ j, 0 ≤ z j) ∧ Rows A 0 z ∧ 0 < pair u z

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem pair_swap (b v : I → K) : pair b v = pair v b := by
  simp only [pair,mul_comm]

theorem scaled_lower (hx : ∀ j, 0 ≤ x j) (ha : ∀ j, t*u j ≤ pair v (A j)) :
    t*pair u x ≤ pair v (act univ A x) := by
  rw [flip,pair,mul_sum]
  exact sum_le_sum fun j _ => by
    rw [←mul_assoc,mul_comm (t*u j)]
    exact mul_le_mul_of_nonneg_left (ha j) (hx j)

theorem scaled_upper (hv : ∀ i, 0 ≤ v i) (he : ∀ i, act univ A x i ≤ t*b i) :
    pair v (act univ A x) ≤ t*pair v b := by
  apply (pair_mono hv he).trans
  simp only [pair,mul_left_comm t,mul_sum,le_refl]

theorem weak (hx : ∀ j, 0 ≤ x j) (he : Rows A b x) (hv : Supports A u v) :
    pair u x ≤ pair v b := by
  have hl := scaled_lower (t:=1) (A:=A) (u:=u) (v:=v) hx
    (fun j => by simpa only [one_mul] using hv.2 j)
  rw [one_mul] at hl
  exact hl.trans (pair_mono hv.1 he)

omit [Fintype I] in
theorem move (hx : Pattern d x) (he : Rows A b x) (hz : Ray A u z) (ht : 0 ≤ t) :
    Pattern d (fun j => x j+t*z j) ∧ Rows A b (fun j => x j+t*z j) ∧
    pair u (fun j => x j+t*z j) = pair u x + t*pair u z := by
  have hp (j : J) := mul_nonneg ht (hz.1 j)
  refine ⟨fun j => ⟨add_nonneg (hx j).1 (hp j),
    fun hj => add_pos_of_pos_of_nonneg ((hx j).2 hj) (hp j)⟩,fun i => ?_,?_⟩
  · have hh : act univ A (fun j => x j+t*z j) i =
        act univ A x i + t*act univ A z i := by
      simp only [act,add_mul,mul_assoc,sum_add_distrib,mul_sum]
    rw [hh]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (hz.2.1 i))).trans (he i)
  simp only [pair,mul_add,sum_add_distrib,mul_sum,mul_left_comm t]

omit [Fintype I] in
theorem large (hx : Pattern d x) (he : Rows A b x) (hz : Ray A u z) (B : K) :
    ∃ w, Pattern d w ∧ Rows A b w ∧ B < pair u w := by
  let t := max 0 ((B+1-pair u x)/pair u z)
  obtain ⟨hp,hr,hu⟩ := move hx he hz (show 0 ≤ t from le_max_left _ _)
  refine ⟨_,hp,hr,?_⟩
  rw [hu]
  have ht : B+1-pair u x ≤ t*pair u z := (div_le_iff₀ hz.2.2).mp (le_max_right _ _)
  linarith only [ht]

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.pair_swap
#print axioms Kasumi.Impact.Cone.Price.scaled_lower
#print axioms Kasumi.Impact.Cone.Price.scaled_upper
#print axioms Kasumi.Impact.Cone.Price.weak
#print axioms Kasumi.Impact.Cone.Price.move
#print axioms Kasumi.Impact.Cone.Price.large
