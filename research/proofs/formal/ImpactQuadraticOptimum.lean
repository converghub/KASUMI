import ImpactQuadraticBetween

/-! An attained optimum for either sign. One curved row bounds an entire objective sublevel. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}


variable {μ : ℝ}

def Extreme (Z : ι → Row) (μ u : ℝ) (r : Quote) :=
  Feasible Z u r ∧ ∀ x y, Feasible Z x y → μ*u ≤ μ*x

def sublevel (Z : ι → Row) (μ v : ℝ) : Set (ℝ × Quote) :=
  {x | Feasible Z x.1 x.2} ∩ {x | μ*x.1 ≤ μ*v}

theorem sublevel_closed : IsClosed (sublevel Z μ v) := by
  apply IsClosed.inter
  · simp only [Feasible,setOf_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_le continuous_const
    simp only [eval,normSq]
    fun_prop
  exact isClosed_le (continuous_const.mul continuous_fst) continuous_const

def cost (z : Row) (v : ℝ) := z.e + z.d*v + (z.a^2+z.b^2)/z.k

theorem cost_bound {z : Row} (hk : 0 < z.k) (he : 0 ≤ eval z u r) :
    z.d*(v-u) + z.k/4*normSq r ≤ cost z v := by
  unfold cost
  rw [← sub_le_iff_le_add',le_div_iff₀ hk]
  unfold eval normSq at he
  unfold normSq
  linear_combination z.k * he +
    sq_nonneg (z.k*r.1/2-z.a) + sq_nonneg (z.k*r.2/2-z.b)

theorem same_order {d : ℝ} (hd : 0 < μ*d) : μ*u ≤ μ*v ↔ d*u ≤ d*v := by
  have pos {a : ℝ} (h : 0 < a) (x y : ℝ) : a*x ≤ a*y ↔ x ≤ y :=
    ⟨fun hh => le_of_mul_le_mul_left hh h,fun hh => mul_le_mul_of_nonneg_left hh h.le⟩
  rcases mul_pos_iff.mp hd with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [pos h₁,pos h₂]
  have he {a : ℝ} (h : a < 0) : a*u ≤ a*v ↔ v ≤ u := by
    rw [←neg_le_neg_iff,←neg_mul,←neg_mul,pos (neg_pos.mpr h)]
  rw [he h₁,he h₂]

theorem bounded_pair {z : Row} (hd : 0 < μ*z.d) (hk : 0 < z.k)
    (hc : μ*u ≤ μ*v) (he : 0 ≤ eval z u r) :
    |v-u| ≤ cost z v/|z.d| ∧ normSq r ≤ 4*cost z v/z.k := by
  have hb := cost_bound (v := v) hk he
  have h0 := sub_nonneg.mpr ((same_order hd).mp hc)
  rw [←mul_sub] at h0
  have hn := mul_nonneg (div_nonneg hk.le (show (0:ℝ) ≤ 4 by norm_num)) (norm_nonneg r)
  have hm := right_ne_zero_of_mul hd.ne'
  constructor
  · rw [le_div_iff₀ (abs_pos.mpr hm),mul_comm,←abs_mul,abs_of_nonneg h0]
    linarith
  rw [le_div_iff₀ hk]
  linarith

theorem sublevel_compact {i : ι} (hd : 0 < μ*(Z i).d) (hk : 0 < (Z i).k) :
    IsCompact (sublevel Z μ v) := by
  let z := Z i
  let a := cost z v / |z.d|
  let b := 4*cost z v/z.k
  have hx : IsCompact (Icc (v-a) (v+a) ×ˢ (Icc (-(b+1)) (b+1) ×ˢ Icc (-(b+1)) (b+1))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  apply hx.of_isClosed_subset sublevel_closed
  intro x h
  obtain ⟨hu,hr⟩ := bounded_pair hd hk h.2 (h.1 i)
  change |v-x.1| ≤ a at hu
  change x.2.1^2+x.2.2^2 ≤ b at hr
  rw [abs_sub_le_iff] at hu
  refine ⟨⟨by linarith,by linarith⟩,?_,?_⟩
  · constructor <;> nlinarith [sq_nonneg (x.2.1-1),sq_nonneg (x.2.1+1),sq_nonneg x.2.2]
  · constructor <;> nlinarith [sq_nonneg (x.2.2-1),sq_nonneg (x.2.2+1),sq_nonneg x.2.1]

theorem optimum (ht : 0 < t) (hz : Curvature t Z) (hv : Strict Z v)
    {i : ι} (hd : 0 < μ*(Z i).d) : ∃ u r, Extreme Z μ u r := by
  have hk := (mul_pos ht (abs_pos.mpr (right_ne_zero_of_mul hd.ne'))).trans_le (hz i)
  obtain ⟨s,hs⟩ := hv
  have he : (sublevel Z μ v).Nonempty := ⟨(v,s),fun j => (hs j).le,le_refl (μ*v)⟩
  obtain ⟨⟨a,b⟩,ha,hb⟩ := (sublevel_compact hd hk).exists_isMinOn he
    (f := fun x => μ*x.1) (continuous_const.mul continuous_fst).continuousOn
  refine ⟨a,b,ha.1,fun u r hr => ?_⟩
  rcases le_total (μ*u) (μ*v) with h|h
  · exact hb (show (u,r) ∈ sublevel Z μ v from ⟨hr,h⟩)
  exact le_trans ha.2 h

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.sublevel_closed
#print axioms Kasumi.Impact.Envelope.Quadratic.cost_bound
#print axioms Kasumi.Impact.Envelope.Quadratic.same_order
#print axioms Kasumi.Impact.Envelope.Quadratic.bounded_pair
#print axioms Kasumi.Impact.Envelope.Quadratic.sublevel_compact
#print axioms Kasumi.Impact.Envelope.Quadratic.optimum
