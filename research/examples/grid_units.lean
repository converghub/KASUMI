import grid_integer_dense
import grid_polynomial

/-! Integer coefficients of a reconstructed time step. The displacement
and velocity arrays are the complete polynomials, including the corrections.
Both use the extra resolution factor a. The applied loads retain the
original grid scale. -/

namespace Kasumi.Grid.Integer.Model

open Mesh.Polynomial

variable {I R : Type} (m : Model I R) (a : ℤ) (D V : ℕ → Vector I) (F G : Vector I)

noncomputable def coefficient (j : ℕ) : State I :=
  (scaled (m.T*m.S*a) (D j), scaled (m.S*a) (V j))

noncomputable def endpoint (z : Vector I) := scaled (m.S*m.L) z

def forceCoeff : ℕ → Vector I
  | 0 => F
  | 1 => G - F
  | _ + 2 => 0

variable [Fintype I] [Fintype R]

def traction (j : ℕ) : Vector R := fun b =>
  2 * m.k b * m.row (D j) b + m.r b * m.row (V j) b

/-- Integer coefficient of the momentum residual integrated in time units,
before multiplication by the normalized power of time. -/
def impulse (j : ℕ) : Vector I := fun b =>
  m.T^2 * m.C * m.m2 b * ((j : ℤ)+1) * V (j+1) b +
  m.adj (m.traction D V j) b - 2 * m.T * m.C * a * forceCoeff F G j b

/-- One signed entry of the Gram matrix of dissipated heat. -/
def moment (v w : Vector I) (k : Fin 4) :=
  ∑ b, if m.channel b = k then m.r b * m.row v b * m.row w b else 0

omit [Fintype I] [Fintype R] in
theorem endpoint_coeff (j : ℕ) :
    force (m.endpoint F) (m.endpoint G) j = m.endpoint (forceCoeff F G j) := by
  funext i
  match j with
  | 0 => rfl
  | 1 =>
    simp only [force,forceCoeff,endpoint,Pi.sub_apply,scaled,Int.cast_sub,sub_div]
  | j+2 => simp [force,forceCoeff,endpoint,scaled]

theorem traction_scaled (j : ℕ) :
    m.mesh.load (m.coefficient a D V j).1 (m.coefficient a D V j).2 =
      scaled (m.loadScale*a) (m.adj (m.traction D V j)) := by
  rw [Mesh.load, ← m.adj_scaled]
  apply congrArg m.mesh.adj
  funext b
  rw [coefficient,m.row_scaled,m.row_scaled]
  simp only [mesh,scaled,traction,loadScale]
  push_cast
  ring

theorem defect_first (j : ℕ)
    (hd : ∀ b, ((j:ℤ)+1)*D (j+1) b = V j b) :
    (defect m.mesh m.h (m.coefficient a D V) (m.endpoint F) (m.endpoint G) j).1 = 0 := by
  funext b
  simp only [defect,Mesh.rate,Prod.fst_sub,Prod.smul_fst,coefficient,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,Pi.zero_apply,scaled,h,← hd b]
  push_cast
  ring

theorem defect_second (j : ℕ) (ha : 0 < a) (b : I) :
    m.mesh.mass b *
      (defect m.mesh m.h (m.coefficient a D V) (m.endpoint F) (m.endpoint G) j).2 b =
      scaled (m.P*a) (m.impulse a D V F G j) b := by
  rw [defect, m.endpoint_coeff, Mesh.rate, m.traction_scaled]
  simp only [Prod.snd_sub,Prod.smul_snd,coefficient,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    mesh,h,endpoint,scaled,P,loadScale,impulse]
  push_cast
  have := m.time
  have := m.unit
  have := m.scale
  have := m.volume
  have := m.positive b
  field_simp
  ring

theorem defect_square (j : ℕ) (ha : 0 < a)
    (hd : ∀ b, ((j:ℤ)+1)*D (j+1) b = V j b) :
    m.mesh.energyNorm
      (defect m.mesh m.h (m.coefficient a D V) (m.endpoint F) (m.endpoint G) j) ^ 2 =
      (∑ b, (m.impulse a D V F G j b:ℝ)^2 / m.m2 b) * (2*m.L) / ((m.P:ℝ)*a)^2 := by
  rw [Mesh.square_eq,Mesh.square,m.defect_first a D V F G j hd]
  have hz (b : R) : m.mesh.row 0 b = 0 := by simp [Mesh.row]
  simp [hz]
  rw [Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  rw [(eq_div_iff (m.mesh.positive b).ne').mpr
    ((mul_comm _ _).trans (m.defect_second a D V F G j ha b))]
  simp only [mesh,scaled]
  push_cast
  have := m.positive b
  have := m.volume
  have := m.P_pos
  field_simp
  ring

theorem defect_norm (j : ℕ) (ha : 0 < a)
    (hd : ∀ b, ((j:ℤ)+1)*D (j+1) b = V j b) :
    m.mesh.energyNorm
      (defect m.mesh m.h (m.coefficient a D V) (m.endpoint F) (m.endpoint G) j) =
    Real.sqrt ((m.cost (m.impulse a D V F G j) : ℝ) / (a:ℝ)^2) := by
  have e := m.defect_square a D V F G j ha hd
  rw [← Real.sqrt_sq (show 0 ≤ m.mesh.energyNorm _ from Real.sqrt_nonneg _), e]
  congr 1
  rw [cost,weighted]
  push_cast
  ring

theorem cross_scaled (i j : ℕ) (k : Fin 4) :
    m.h * cross m.mesh k (m.coefficient a D V i).2 (m.coefficient a D V j).2 =
      (m.moment (V i) (V j) k:ℝ) / ((m.heatScale:ℝ)*a^2) := by
  rw [cross,moment]
  push_cast
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  rw [coefficient,coefficient,m.row_scaled,m.row_scaled]
  simp only [mesh,h,heatScale,P]
  split
  · push_cast
    ring
  · simp

/-- Upper bounds on each unscaled square root can be checked over the
rationals. The change of time variable contributes 1/(j+1). -/
theorem step_cost_le (n : ℕ) (ha : 0 < a)
    (hd : ∀ j ≤ n, ∀ b, ((j:ℤ)+1)*D (j+1) b = V j b)
    (upper : ℕ → ℚ) (hn : ∀ j ≤ n, 0 ≤ upper j)
    (hs : ∀ j ≤ n, m.cost (m.impulse a D V F G j) ≤ (upper j)^2) :
    Mesh.Polynomial.cost m.mesh m.h n (m.coefficient a D V) (m.endpoint F) (m.endpoint G) ≤
      ((∑ j ∈ Finset.range (n+1), upper j / (a*((j:ℚ)+1)) : ℚ) : ℝ) := by
  rw [Mesh.Polynomial.cost]
  push_cast
  apply Finset.sum_le_sum
  intro j hj
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [m.defect_norm a D V F G j ha (hd j hle), div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hu : 0 ≤ (upper j:ℝ) := by exact_mod_cast hn j hle
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast hs j hle

/-- Full rational loss matrix sum with the given number of velocity coefficients. -/
def gramValue (n : ℕ) (k : Fin 4) : ℚ :=
  (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    (m.moment (V i) (V j) k:ℚ) / ((i:ℚ) + j + 1)) / ((m.heatScale:ℚ)*a^2)

theorem gram_value (n : ℕ) (k : Fin 4) :
    gram m.mesh m.h n (m.coefficient a D V) k = (m.gramValue a V (n+1) k : ℝ) := by
  rw [gram,gramValue]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [m.cross_scaled]
  ring

/-- The displacement may be degree n when velocity has degree at most n-1.
The heat code then needs only the first n velocity coefficients. -/
theorem gram_short (n : ℕ) (k : Fin 4) (hv : V n = 0) :
    gram m.mesh m.h n (m.coefficient a D V) k = (m.gramValue a V n k : ℝ) := by
  rw [m.gram_value]
  have left (w : Vector I) : m.moment 0 w k = 0 := by simp [moment,row]
  have right (w : Vector I) : m.moment w 0 k = 0 := by simp [moment,row]
  simp [gramValue,Finset.sum_range_succ,hv,left,right]

end Kasumi.Grid.Integer.Model

#print axioms Kasumi.Grid.Integer.Model.endpoint_coeff
#print axioms Kasumi.Grid.Integer.Model.traction_scaled
#print axioms Kasumi.Grid.Integer.Model.defect_first
#print axioms Kasumi.Grid.Integer.Model.defect_second
#print axioms Kasumi.Grid.Integer.Model.defect_square
#print axioms Kasumi.Grid.Integer.Model.defect_norm
#print axioms Kasumi.Grid.Integer.Model.cross_scaled
#print axioms Kasumi.Grid.Integer.Model.step_cost_le
#print axioms Kasumi.Grid.Integer.Model.gram_value
#print axioms Kasumi.Grid.Integer.Model.gram_short
