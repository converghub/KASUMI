import ExactCG
import HeatResponse

/-! Positive mass or heat capacity, with arbitrary symmetric nonnegative
conductances. Subtracting the known mean removes one search dimension
even for a disconnected graph. -/
noncomputable section
namespace Kasumi.WeightedGraph
open PhaseDrag PhaseAffine Finset Module

variable {I : Type*} [Fintype I] (m : I → ℝ) (k : I → I → ℝ) (a : ℝ)

def pair : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ where
  toFun x := {
    toFun := fun y => ∑ i, m i*x i*y i
    map_add' := fun y z => by simp [mul_add,sum_add_distrib]
    map_smul' := fun c y => by simp [mul_sum,mul_left_comm] }
  map_add' x y := by ext z; simp [mul_add,add_mul,sum_add_distrib]
  map_smul' c x := by ext z; simp [mul_sum,mul_left_comm,mul_assoc]

def op : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun x i := x i + a*(lap k x i / m i)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,lap,add_sub_add_comm,mul_add,sum_add_distrib,add_div]
    ring
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,lap,←mul_sub, RingHom.id_apply]
    simp only [mul_left_comm (k i _) c,←mul_sum]
    ring

def mean (b : I → ℝ) : I → ℝ := fun _ => (∑ i, m i*b i) / (∑ i, m i)
def fluct := LinearMap.ker (pair m (fun _ => 1))

theorem apply (x : I → ℝ) (i : I) : op m k a x i = x i+a*(lap k x i/m i) := rfl
theorem value (x y : I → ℝ) : pair m x y = ∑ i, m i*x i*y i := rfl
theorem symm (x y : I → ℝ) : pair m x y = pair m y x := by
  simp only [value]
  exact sum_congr rfl fun i _ => by ring
theorem mem (x : I → ℝ) : x ∈ fluct m ↔ (∑ i, m i*x i) = 0 := by
  simp [fluct,LinearMap.mem_ker,value]
theorem constant (c : ℝ) : op m k a (fun _ => c) = (fun _ => c) := by
  ext i
  simp [apply,lap]

variable {m k a}
theorem pos (hm : ∀ i, 0 < m i) (x : I → ℝ) (hx : x ≠ 0) : 0 < pair m x x := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  simp only [Pi.zero_apply] at hj
  rw [value]
  simp_rw [mul_assoc,←_root_.sq]
  exact sum_pos' (fun i _ => mul_nonneg (hm i).le (sq_nonneg _))
    ⟨j,mem_univ _,mul_pos (hm j) (sq_pos_of_ne_zero hj)⟩

theorem green (hm : ∀ i, 0 < m i) (k : I → I → ℝ) (a : ℝ) (x y : I → ℝ) :
    pair m x (op m k a y) = pair m x y + a*dot x (lap k y) := by
  rw [value,value,dot,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [apply]
  have h := hm i
  field_simp
  ring

theorem self (hm : ∀ i, 0 < m i) (hk : Law k) (a : ℝ) (x y : I → ℝ) :
    pair m x (op m k a y) = pair m y (op m k a x) := by
  rw [green hm,green hm,symm m x y,self_adjoint hk.1 x y]

theorem definite (hm : ∀ i, 0 < m i) (hk : Law k) (ha : 0 ≤ a) (x : I → ℝ)
    (hx : x ≠ 0) : 0 < pair m x (op m k a x) := by
  rw [green hm]
  exact add_pos_of_pos_of_nonneg (pos hm x hx) (mul_nonneg ha (HeatResponse.dot_nonneg hk x))

theorem injective (hm : ∀ i, 0 < m i) (hk : Law k) (ha : 0 ≤ a) :
    Function.Injective (op m k a) := by
  intro x y he
  by_contra hn
  have hp := definite hm hk ha (x-y) (sub_ne_zero.mpr hn)
  rw [map_sub (op m k a),he,sub_self,map_zero] at hp
  exact (lt_irrefl _ hp)

theorem conserves (hm : ∀ i, 0 < m i) (hk : Law k) (a : ℝ) (x : I → ℝ) :
    (∑ i, m i*op m k a x i) = ∑ i, m i*x i := by
  have hh := green hm k a (fun _ => 1) x
  simpa only [value,mul_one,dot,one_mul,balanced_force hk.1,mul_zero,add_zero] using hh

theorem stable (hm : ∀ i, 0 < m i) (hk : Law k) (a : ℝ) :
    ∀ x ∈ fluct m, op m k a x ∈ fluct m := by
  intro x hx
  rw [mem,conserves hm hk]
  exact (mem _ _).mp hx

theorem setup (hm : ∀ i, 0 < m i) (hk : Law k) (ha : 0 ≤ a) :
    ExactCG.Setup (pair m) (op m k a) (fluct m) :=
  ⟨symm m, pos hm, self hm hk a, definite hm hk ha, stable hm hk a⟩

variable [Nonempty I]

theorem mass (hm : ∀ i, 0 < m i) : 0 < ∑ i, m i := sum_pos (fun i _ => hm i) univ_nonempty

theorem start (hm : ∀ i, 0 < m i) (k : I → I → ℝ) (a : ℝ) (b : I → ℝ) :
    b - op m k a (mean m b) ∈ fluct m := by
  unfold mean
  rw [constant,mem]
  simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,←sum_mul]
  rw [mul_div_cancel₀ _ (mass hm).ne',sub_self]

theorem bound (hm : ∀ i, 0 < m i) : finrank ℝ (fluct m) ≤ Fintype.card I - 1 := by
  have hn : fluct m < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have hh : (fun _ => (1:ℝ)) ∈ fluct m := he.symm ▸ Submodule.mem_top
    rw [mem] at hh
    exact (mass hm).ne' (by simpa using hh)
  have hf := Submodule.finrank_lt_finrank_of_lt hn
  rw [finrank_top,Module.finrank_pi] at hf
  omega

def approx (m : I → ℝ) (k : I → I → ℝ) (a : ℝ) (b : I → ℝ) (n : ℕ) :=
  ExactCG.solve (pair m) (op m k a) b (mean m b) n

def solve (m : I → ℝ) (k : I → I → ℝ) (a : ℝ) (b : I → ℝ) :=
  approx m k a b (Fintype.card I - 1)

theorem exact (hm : ∀ i, 0 < m i) (hk : Law k) (ha : 0 ≤ a) (b : I → ℝ) :
    op m k a (solve m k a b) = b :=
  ExactCG.exact _ _ _ _ (fluct m) (symm m) (pos hm) (self hm hk a) (definite hm hk ha)
    (stable hm hk a) (start hm k a b) _ (bound hm)

end Kasumi.WeightedGraph
#print axioms Kasumi.WeightedGraph.apply
#print axioms Kasumi.WeightedGraph.value
#print axioms Kasumi.WeightedGraph.symm
#print axioms Kasumi.WeightedGraph.mem
#print axioms Kasumi.WeightedGraph.constant
#print axioms Kasumi.WeightedGraph.pos
#print axioms Kasumi.WeightedGraph.green
#print axioms Kasumi.WeightedGraph.self
#print axioms Kasumi.WeightedGraph.definite
#print axioms Kasumi.WeightedGraph.injective
#print axioms Kasumi.WeightedGraph.conserves
#print axioms Kasumi.WeightedGraph.stable
#print axioms Kasumi.WeightedGraph.setup
#print axioms Kasumi.WeightedGraph.mass
#print axioms Kasumi.WeightedGraph.start
#print axioms Kasumi.WeightedGraph.bound
#print axioms Kasumi.WeightedGraph.exact
