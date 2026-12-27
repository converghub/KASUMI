import SimplexShapeUnits

/-! At a frozen test and trial field, a change of the incident RT rates
induces a linear change in the volume reaction. Its tensor is independent
of the curved geometry. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n : ℕ} {α : Type} [Fintype α]

def trial (s : α → Slot I) (u : α → ℝ) := combine (fun i => shapeFn (s i)) u

def forceLoad (s : α → Slot I) (p q : α → ℝ) (f : Side I) :=
  ∑ i, p i * ∑ j, q j * ((forceTensor f (s i) (s j) : ℝ) / tensorDen (Fintype.card I))

def volumeReaction (V : Volume I n) (v : Field I) (p q : Scalar I) :=
  (integrate V (fun x => q x * advect v p x) - integrate V (fun x => p x * advect v q x)) / 2

def pairLoad (V : Volume I n) (p q : Scalar I) (f : Side I) :=
  fact (Fintype.card I-1) * (rayIntegral V f q p - rayIntegral V f p q) / 2

theorem poly_trial (s : α → Slot I) (u : α → ℝ) : Poly 2 (trial s u) :=
  poly_combine (fun i => poly_shapeFn (s i)) u

theorem force_load_formula (V : Volume I n) (hn : 4 ≤ n) (s : α → Slot I)
    (p q : α → ℝ) (f : Side I) :
    forceLoad s p q f = pairLoad V (trial s p) (trial s q) f := by
  let φ (i : α) := shapeFn (s i)
  have he : ∀ i, Poly 2 (φ i) := fun i => poly_shapeFn (s i)
  have h₁ := ray_combination V f φ he q p
  have h₂ := ray_combination V f φ he p q
  unfold forceLoad pairLoad trial
  rw [h₁,h₂]
  simp only [tensor_local V hn,mul_sum,div_eq_mul_inv]
  rw [sum_comm (f := fun i j => q i * (p j * rayIntegral V f (φ i) (φ j)))]
  simp only [← sum_sub_distrib,mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold φ
  ring

theorem advect_add (u v : Field I) (p : Scalar I) (x : Pt I) :
    advect (fun i y => u i y + v i y) p x = advect u p x + advect v p x := by
  simp only [advect,add_mul,sum_add_distrib]

theorem volume_shift (V : Volume I n) (v : Field I) (p q : Scalar I) (δ : Side I → ℝ) :
    volumeReaction V (fun i x => v i x + rt δ i x) p q - volumeReaction V v p q =
      ∑ f, δ f * pairLoad V p q f := by
  simp only [volumeReaction,advect_add v (rt δ),mul_add,integrate_add,rt_integral]
  calc
    _ = (fact (Fintype.card I-1) * (∑ f, δ f * rayIntegral V f q p) -
        fact (Fintype.card I-1) * (∑ f, δ f * rayIntegral V f p q)) / 2 := by ring
    _ = _ := by
      simp only [mul_sum,← sum_sub_distrib,div_eq_mul_inv,sum_mul]
      exact sum_congr rfl fun f _ => by unfold pairLoad; ring

theorem update_shift {m : ℕ} (v : Field I) (c : Index I m → ℝ) (δ η : Side I → ℝ) :
    updated v δ c = fun i x => updated v η c i x + rt (increment δ η) i x := by
  funext i x
  unfold updated rt increment
  rw [incidence_sub]
  ring

theorem frozen_volume {m : ℕ} (V : Volume I n) (hn : 4 ≤ n) (s : α → Slot I)
    (p q : α → ℝ) (v : Field I) (c : Index I m → ℝ) (δ η : Side I → ℝ) :
    volumeReaction V (updated v δ c) (trial s p) (trial s q) -
    volumeReaction V (updated v η c) (trial s p) (trial s q) =
      ∑ f, (δ f-η f) * forceLoad s p q f := by
  rw [update_shift v c δ η,volume_shift]
  simp only [force_load_formula V hn,increment]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.poly_trial
#print axioms Kasumi.Simplex.force_load_formula
#print axioms Kasumi.Simplex.advect_add
#print axioms Kasumi.Simplex.volume_shift
#print axioms Kasumi.Simplex.update_shift
#print axioms Kasumi.Simplex.frozen_volume
