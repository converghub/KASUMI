import ImpactCylinderRimCount

/-! Error factors refer to independent absolute errors in the five scalar
energy readings of one fixed test. Momentum uses the Euclidean norm. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

def sqv (u : Vec) := dot u u

theorem sqv_nonneg (u : Vec) : 0 ≤ sqv u :=
  Finset.sum_nonneg (s := Finset.univ) (f := fun i => u i * u i) fun _ _ => mul_self_nonneg _

theorem sqv_zero {u : Vec} : sqv u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have he := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun i => u i * u i) (fun i _ => mul_self_nonneg _)).mp h
    exact funext fun i => mul_self_eq_zero.mp (he i (Finset.mem_univ _))
  rintro rfl
  simp [sqv,dot]

theorem sqv_pos {u : Vec} (hu : u ≠ 0) : 0 < sqv u :=
  (sqv_nonneg u).lt_of_ne (Ne.symm (mt sqv_zero.mp hu))

theorem sqv_scale (a : ℝ) (u : Vec) : sqv (a • u) = a^2 * sqv u := by
  simp [sqv,dot,Fin.sum_univ_three]
  ring

theorem sqv_difference (a : ℝ) (u v : Vec) :
    sqv (u - a • v) = sqv u - 2*a*dot u v + a^2*sqv v := by
  simp [sqv,dot,Fin.sum_univ_three]
  ring

theorem sqv_parallelogram (u v : Vec) :
    sqv (u + v) + sqv (u - v) = 2*sqv u + 2*sqv v := by
  simp [sqv,dot,Fin.sum_univ_three]
  ring

def Capped {n : ℕ} (V : Fin n → Vec) (a : ℝ) := ∀ i, sqv (V i) ≤ 3*a^2

structure Limits (x : Rows) (E P M : ℝ) : Prop where
  energy : |x.1| ≤ E
  momentum : sqv x.2.1 ≤ P^2
  mass : |x.2.2| ≤ M

def Width {n : ℕ} (V : Fin n → Vec) (E P M : ℝ) :=
  ∀ x : Rows, (∀ i, |evaluate x (V i)| ≤ 1) → Limits x E P M

def Robust {n : ℕ} (V : Fin n → Vec) (estimate : (Fin n → ℝ) → Rows) (ε E P M : ℝ) :=
  ∀ (I β : Type) [Fintype I] [Fintype β] (p : Flow.Mesh I)
    (W : β → Surface.Layer (Flow.State I)), Boost.Spatial p → Flow.SmoothFlux p →
    ∀ φ, Test φ → ∀ s, (∀ i, |s i - energyOnly p W φ (V i)| ≤ ε) →
      Limits (estimate s - testRows p W φ) (ε*E) (ε*P) (ε*M)

theorem centered_scalar {u z R : ℝ} (h₁ : |u-z| ≤ R) (h₂ : |u- -z| ≤ R) :
    |z| ≤ R := by
  rw [abs_le] at *
  constructor <;> linarith

theorem centered_bound {ε E P M : ℝ} (hε : 0 < ε) {x y : Rows}
    (ha : Limits (y - ε • x) (ε*E) (ε*P) (ε*M))
    (hb : Limits (y - (-ε) • x) (ε*E) (ε*P) (ε*M)) : Limits x E P M := by
  have hx {u z R : ℝ} (h : |u-ε*z| ≤ ε*R) (k : |u- -ε*z| ≤ ε*R) : |z| ≤ R := by
    rw [neg_mul] at k
    have hc := centered_scalar h k
    rw [abs_mul,abs_of_pos hε] at hc
    exact le_of_mul_le_mul_left hc hε
  refine ⟨hx ha.energy hb.energy,?_,hx ha.mass hb.mass⟩
  have ht := hb.momentum
  change sqv (y.2.1 - (-ε) • x.2.1) ≤ _ at ht
  rw [neg_smul,sub_neg_eq_add] at ht
  have hs := ha.momentum
  change sqv (y.2.1 - ε • x.2.1) ≤ _ at hs
  have h := add_le_add ht hs
  rw [sqv_parallelogram,sqv_scale,mul_pow] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hε)
  linarith [sqv_nonneg y.2.1]

theorem necessary_width {n : ℕ} {V : Fin n → Vec} {F : (Fin n → ℝ) → Rows}
    {ε E P M : ℝ} (hε : 0 < ε) (h : Robust V F ε E P M) : Width V E P M := by
  intro x hx
  have k (t : ℝ) (ht : |t| = ε) : Limits (F 0 - t • x) (ε*E) (ε*P) (ε*M) := by
    obtain ⟨r,l,hr⟩ := every_jump (t • x)
    obtain ⟨hp,hc,_⟩ := trial_regular l r
    obtain ⟨φ,hφ,_,hg⟩ := normalized_test
    have hs (i : Fin n) : |(0 : Fin n → ℝ) i - energyOnly (trialPair l r) bare φ (V i)| ≤ ε := by
      rw [trial_reading l r hφ,hg,one_mul,realization,hr,evaluate_scale,
        Pi.zero_apply,zero_sub,abs_neg,abs_mul,ht]
      exact mul_le_of_le_one_right hε.le (hx i)
    have hh := h _ _ _ _ hp hc _ hφ _ hs
    rwa [trial_rows l r hφ,hg,one_smul,realization,hr] at hh
  exact centered_bound hε (k _ (abs_of_pos hε)) (k _ ((abs_neg ε).trans (abs_of_pos hε)))

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.sqv_nonneg
#print axioms Kasumi.Impact.Atlas.Cylinder.sqv_zero
#print axioms Kasumi.Impact.Atlas.Cylinder.sqv_pos
#print axioms Kasumi.Impact.Atlas.Cylinder.sqv_scale
#print axioms Kasumi.Impact.Atlas.Cylinder.sqv_difference
#print axioms Kasumi.Impact.Atlas.Cylinder.sqv_parallelogram
#print axioms Kasumi.Impact.Atlas.Cylinder.centered_scalar
#print axioms Kasumi.Impact.Atlas.Cylinder.centered_bound
#print axioms Kasumi.Impact.Atlas.Cylinder.necessary_width
