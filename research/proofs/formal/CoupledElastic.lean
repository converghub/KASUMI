import PhaseDrag
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Finite deformation. Dots mean differentiation along a material path.
The potential is specific stored energy, and the Eulerian elastic stress
is density times the product of its gradient with the transpose of F. -/
noncomputable section
namespace Kasumi.Coupled
open Finset

abbrev Axis := Fin 3
abbrev Vec := Axis → ℝ
abbrev Mat := Axis → Vec

def contract (A B : Mat) : ℝ := ∑ i, ∑ j, A i j * B i j
def stretch (G F : Mat) : Mat := fun i a => ∑ j, G i j * F j a
def elastic (P F : Mat) : Mat := fun i j => ∑ a, P i a * F j a

def Potential (W : Mat → ℝ) (P : Mat → Mat) : Prop :=
  ∀ (F : ℝ → Mat) (t : ℝ) (B : Mat),
    (∀ i j, HasDerivAt (fun s => F s i j) (B i j) t) →
    HasDerivAt (fun s => W (F s)) (contract (P (F t)) B) t

theorem elastic_power (P F G : Mat) :
    contract P (stretch G F) = contract (elastic P F) G := by
  unfold contract stretch elastic
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  ring

theorem stored_rate {W : Mat → ℝ} {P : Mat → Mat} (h : Potential W P)
    {F : ℝ → Mat} {t : ℝ} {G : Mat}
    (hf : ∀ i j, HasDerivAt (fun s => F s i j) (stretch G (F t) i j) t) :
    HasDerivAt (fun s => W (F s)) (contract (elastic (P (F t)) (F t)) G) t := by
  rw [← elastic_power]
  exact h F t _ hf

theorem potential_zero : Potential (fun _ => 0) (fun _ _ _ => 0) := by
  intro F t B _
  simpa [contract] using hasDerivAt_const t (0 : ℝ)

def eye : Mat := fun i j => if i = j then 1 else 0
def gram (A B : Mat) : Mat := fun i j => ∑ k, A k i * B k j
/-- The material tensor FᵀF-I is twice the Green strain. -/
def green (F : Mat) : Mat := fun i j => gram F F i j - eye i j

/-- St Venant–Kirchhoff energy with first Lamé coefficient zero. -/
def greenEnergy (μ : ℝ) (F : Mat) := μ/4 * contract (green F) (green F)
def greenGradient (μ : ℝ) (F : Mat) : Mat := fun i a => μ * stretch F (green F) i a

theorem green_symm (F : Mat) (i j : Axis) : green F i j = green F j i := by
  simp only [green,gram,eye,eq_comm (a:=i),mul_comm (F _ i)]

theorem gram_contraction (S A B : Mat) :
    contract S (gram A B) = contract (stretch A S) B := by
  simp only [contract,gram,stretch,mul_sum,sum_mul]
  rw [sum_comm]
  simp_rw [sum_comm (f:=fun i k => S i _ * (A k i * B k _))]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem green_rate (F B : Mat) :
    contract (green F) (fun i j => gram B F i j + gram F B i j) =
      2 * contract (stretch F (green F)) B := by
  rw [show ∀ S A C : Mat, contract S (fun i j => A i j + C i j) =
    contract S A + contract S C from fun _ _ _ => by simp [contract,mul_add,sum_add_distrib]]
  have h : contract (green F) (gram B F) = contract (green F) (gram F B) := by
    unfold contract gram
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [green_symm F j i]
    simp only [mul_comm (B _ j)]
  rw [h,gram_contraction,two_mul]

theorem potential_green (μ : ℝ) : Potential (greenEnergy μ) (greenGradient μ) := by
  intro F t B hF
  let H : Mat := fun i j => gram B (F t) i j + gram (F t) B i j
  have hg (i j) : HasDerivAt (fun s => green (F s) i j) (H i j) t := by
    have h := HasDerivAt.sum (u:=univ) fun k _ => (hF k i).mul (hF k j)
    simpa only [green,gram,H,sum_add_distrib] using h.sub_const (eye i j)
  have hd (i j) : HasDerivAt (fun s => green (F s) i j * green (F s) i j)
      (2 * (green (F t) i j * H i j)) t := by
    convert (hg i j).mul (hg i j) using 1
    ring
  have h := (HasDerivAt.sum (u:=univ) fun i _ =>
    HasDerivAt.sum (u:=univ) fun j _ => hd i j).const_mul (μ/4)
  have he : contract (greenGradient μ (F t)) B = μ/4 * (2 * contract (green (F t)) H) := by
    unfold H
    rw [green_rate]
    have hmul : contract (greenGradient μ (F t)) B = μ * contract (stretch (F t) (green (F t))) B := by
      simp only [contract,greenGradient,mul_sum,mul_assoc]
    rw [hmul]
    ring
  rw [he]
  simpa only [contract,greenEnergy,mul_sum] using h

theorem green_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (F : Mat) : 0 ≤ greenEnergy μ F :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _)

def jac (F : Mat) : ℝ := Matrix.det (Matrix.of F)

/-- The Jacobian transport law does not require an inverse deformation. -/
theorem jac_rate {F : ℝ → Mat} {t : ℝ} {G : Mat}
    (hf : ∀ i j, HasDerivAt (fun s => F s i j) (stretch G (F t) i j) t) :
    HasDerivAt (fun s => jac (F s)) ((∑ i, G i i) * jac (F t)) t := by
  have term (i j k : Axis) := ((hf 0 i).mul (hf 1 j)).mul (hf 2 k)
  have hd := (((((term 0 1 2).sub (term 0 2 1)).sub (term 1 0 2)).add (term 1 2 0)).add
    (term 2 0 1)).sub (term 2 1 0)
  simp only [jac,Matrix.det_fin_three,Matrix.of_apply]
  convert hd using 1
  simp only [stretch,Fin.sum_univ_three]
  ring

theorem mass_jac_rate {F : ℝ → Mat} {ρ : ℝ → ℝ} {t : ℝ} {G : Mat}
    (hf : ∀ i j, HasDerivAt (fun s => F s i j) (stretch G (F t) i j) t)
    (hm : HasDerivAt ρ (-ρ t * ∑ i, G i i) t) :
    HasDerivAt (fun s => ρ s * jac (F s)) 0 t := by
  convert hm.mul (jac_rate hf) using 1
  ring

theorem mass_jac_constant {F G : ℝ → Mat} {ρ : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Set.uIcc a b, ∀ i j,
      HasDerivAt (fun s => F s i j) (stretch (G t) (F t) i j) t)
    (hm : ∀ t ∈ Set.uIcc a b, HasDerivAt ρ (-ρ t * ∑ i, G t i i) t) :
    ρ b * jac (F b) = ρ a * jac (F a) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => ρ t * jac (F t)) (f':=fun _ => 0) (a:=a) (b:=b)
    (fun t ht => mass_jac_rate (hf t ht) (hm t ht)) intervalIntegrable_const
  exact sub_eq_zero.mp (by simpa using h.symm)

theorem jac_pos {F G : ℝ → Mat} {ρ : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Set.uIcc a b, ∀ i j,
      HasDerivAt (fun s => F s i j) (stretch (G t) (F t) i j) t)
    (hm : ∀ t ∈ Set.uIcc a b, HasDerivAt ρ (-ρ t * ∑ i, G t i i) t)
    (ha : 0 < ρ a) (hb : 0 < ρ b) (hinit : 0 < jac (F a)) : 0 < jac (F b) := by
  have h : 0 < ρ b * jac (F b) := by
    rw [mass_jac_constant hf hm]
    exact mul_pos ha hinit
  exact pos_of_mul_pos_right h hb.le

/-- Simple shear of the first coordinate in the second direction. -/
def shearGrad : Mat := fun i j => if i = 0 ∧ j = 1 then 1 else 0
def shearMap (t : ℝ) : Mat := fun i j => eye i j + t * shearGrad i j

theorem shear_initial : shearMap 0 = eye := by
  ext i j
  simp [shearMap]

theorem shear_path (t : ℝ) (i j : Axis) :
    HasDerivAt (fun s => shearMap s i j) (stretch shearGrad (shearMap t) i j) t := by
  have he : stretch shearGrad (shearMap t) i j = shearGrad i j := by
    fin_cases i <;> fin_cases j <;> norm_num [stretch,shearMap,eye,shearGrad,Fin.sum_univ_three]
  rw [he]
  simpa [shearMap] using ((hasDerivAt_id' t).mul_const (shearGrad i j)).const_add (eye i j)

theorem shear_volume (t : ℝ) : jac (shearMap t) = 1 := by
  simp +decide [jac,Matrix.det_fin_three,shearMap,eye,shearGrad]

theorem shear_energy (μ t : ℝ) :
    greenEnergy μ (shearMap t) = μ/4 * (2*t^2 + t^4) := by
  unfold greenEnergy
  congr 1
  simp +decide [contract,green,gram,shearMap,eye,shearGrad,Fin.sum_univ_three]
  ring

theorem shear_energy_pos {μ t : ℝ} (hμ : 0 < μ) (ht : t ≠ 0) :
    0 < greenEnergy μ (shearMap t) := by
  rw [shear_energy]
  have h : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  positivity

theorem shear_power (μ t : ℝ) :
    contract (elastic (greenGradient μ (shearMap t)) (shearMap t)) shearGrad = μ * (t+t^3) := by
  apply (stored_rate (potential_green μ) (shear_path t)).unique
  simp_rw [shear_energy]
  convert ((((hasDerivAt_id' t).pow 2).const_mul 2).add ((hasDerivAt_id' t).pow 4)).const_mul
    (μ/4) using 1
  ring

theorem green_rest (μ : ℝ) :
    greenEnergy μ eye = 0 ∧ greenGradient μ eye = fun _ _ => 0 := by
  have h : green eye = fun _ _ => 0 := by
    ext i j
    simp [green,gram,eye,ite_mul,eq_comm (a:=j)]
  constructor
  · simp [greenEnergy,h,contract]
  · ext i j
    simp [greenGradient,stretch,h]

theorem elastic_symm (μ : ℝ) (F : Mat) (i j : Axis) :
    elastic (greenGradient μ F) F i j = elastic (greenGradient μ F) F j i := by
  simp only [elastic,greenGradient,stretch,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [green_symm F a b]
  ring

theorem matrix_eye : Matrix.of eye = 1 := by
  ext i j
  simp [eye,Matrix.one_apply]

theorem matrix_orthogonal (Q : Mat) (hQ : gram Q Q = eye) :
    (Matrix.of Q).transpose * Matrix.of Q = 1 := by
  change Matrix.of (gram Q Q) = _
  rw [hQ,matrix_eye]

theorem gram_frame (Q F : Mat) (hQ : gram Q Q = eye) :
    gram (stretch Q F) (stretch Q F) = gram F F := by
  have h := matrix_orthogonal Q hQ
  apply Matrix.of.injective
  change (Matrix.of Q * Matrix.of F).transpose * (Matrix.of Q * Matrix.of F) =
    (Matrix.of F).transpose * Matrix.of F
  rw [Matrix.transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (Matrix.of Q).transpose,h,Matrix.one_mul]

theorem green_objective (μ : ℝ) (Q F : Mat) (hQ : gram Q Q = eye) :
    greenEnergy μ (stretch Q F) = greenEnergy μ F := by
  have h : green (stretch Q F) = green F := by
    ext i j
    simp only [green,gram_frame Q F hQ]
  rw [greenEnergy,h,greenEnergy]

theorem norm_frame (Q F : Mat) (hQ : gram Q Q = eye) :
    contract (stretch Q F) (stretch Q F) = contract F F := by
  have h (X : Mat) : contract X X = ∑ i, gram X X i i := by
    unfold contract gram
    exact sum_comm
  rw [h,gram_frame Q F hQ,h]

theorem norm_material (Q F : Mat) (hQ : gram Q Q = eye) :
    contract (elastic F Q) (elastic F Q) = contract F F := by
  have he : stretch (elastic F Q) Q = F := by
    apply Matrix.of.injective
    change Matrix.of F * (Matrix.of Q).transpose * Matrix.of Q = Matrix.of F
    rw [Matrix.mul_assoc,matrix_orthogonal Q hQ,Matrix.mul_one]
  rw [← elastic_power,he]

theorem green_isotropic (μ : ℝ) (Q F : Mat) (hQ : gram Q Q = eye) :
    greenEnergy μ (elastic F Q) = greenEnergy μ F := by
  have h : green (elastic F Q) = elastic (stretch Q (green F)) Q := by
    apply Matrix.of.injective
    change (Matrix.of F * (Matrix.of Q).transpose).transpose * (Matrix.of F * (Matrix.of Q).transpose)
        - Matrix.of eye =
      Matrix.of Q * ((Matrix.of F).transpose * Matrix.of F - Matrix.of eye) * (Matrix.of Q).transpose
    have hQQ : Matrix.of Q * (Matrix.of Q).transpose = 1 :=
      Matrix.mul_eq_one_comm.mp (matrix_orthogonal Q hQ)
    rw [matrix_eye,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_one,hQQ,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
  rw [greenEnergy,h,norm_material _ _ hQ,norm_frame Q _ hQ,greenEnergy]

/-- A purely antisymmetric velocity gradient does no elastic work. -/
theorem green_spin (μ : ℝ) (F G : Mat) (hG : ∀ i j, G i j = -G j i) :
    contract (elastic (greenGradient μ F) F) G = 0 := by
  let S := elastic (greenGradient μ F) F
  have h : contract S G = -contract S G := by
    unfold contract
    conv_lhs => rw [sum_comm]
    rw [←sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [←sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hG j i,mul_neg]
    exact congrArg (fun x => -(x * G i j)) (elastic_symm μ F j i)
  change contract S G = 0
  linarith

end Kasumi.Coupled
#print axioms Kasumi.Coupled.elastic_power
#print axioms Kasumi.Coupled.stored_rate
#print axioms Kasumi.Coupled.potential_zero
#print axioms Kasumi.Coupled.green_symm
#print axioms Kasumi.Coupled.gram_contraction
#print axioms Kasumi.Coupled.green_rate
#print axioms Kasumi.Coupled.potential_green
#print axioms Kasumi.Coupled.green_nonneg
#print axioms Kasumi.Coupled.jac_rate
#print axioms Kasumi.Coupled.mass_jac_rate
#print axioms Kasumi.Coupled.mass_jac_constant
#print axioms Kasumi.Coupled.jac_pos
#print axioms Kasumi.Coupled.shear_initial
#print axioms Kasumi.Coupled.shear_path
#print axioms Kasumi.Coupled.shear_volume
#print axioms Kasumi.Coupled.shear_energy
#print axioms Kasumi.Coupled.shear_energy_pos
#print axioms Kasumi.Coupled.shear_power
#print axioms Kasumi.Coupled.green_rest
#print axioms Kasumi.Coupled.elastic_symm
#print axioms Kasumi.Coupled.matrix_eye
#print axioms Kasumi.Coupled.matrix_orthogonal
#print axioms Kasumi.Coupled.gram_frame
#print axioms Kasumi.Coupled.green_objective
#print axioms Kasumi.Coupled.norm_frame
#print axioms Kasumi.Coupled.norm_material
#print axioms Kasumi.Coupled.green_isotropic
#print axioms Kasumi.Coupled.green_spin
