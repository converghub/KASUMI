import InteriorRankTranslate

/-! Root response to a small vertical shift. A direct product and an intermediate value argument give open two-sided speed bounds without differentiating a selected root. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

def sideProduct (f : Fin n → ℝ) (i : Fin n) (t : ℝ) :=
  ∏ j∈Finset.univ.erase i, (t-f j)

def size (f : Fin n → ℝ) (i : Fin n) := |sideProduct f i (f i)|

def direction (x : ℝ) : ℝ := if x<0 then -1 else 1

theorem direction_one (x : ℝ) : |direction x|=1 := by unfold direction;split <;> norm_num

theorem direction_product (x : ℝ) : direction x*x=|x| := by
  unfold direction
  split_ifs with h
  · rw [abs_of_neg h,neg_one_mul]
  rw [abs_of_nonneg (not_lt.mp h),one_mul]

theorem size_positive (hf : StrictMono f) (i : Fin n) : 0<size f i := by
  rw [size,abs_pos,sideProduct,Finset.prod_ne_zero_iff]
  intro j hj
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hf.injective h.symm))

theorem root_expansion (f : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    (monicRow f).eval t=(t-f i)*sideProduct f i t := by
  rw [monic_eval,sideProduct,Finset.mul_prod_erase _ (fun j => t-f j) (Finset.mem_univ i)]

def trial (f : Fin n → ℝ) (i : Fin n) (r h : ℝ) :=
  f i + h*(r*direction (sideProduct f i (f i)))

def normalized (f : Fin n → ℝ) (i : Fin n) (h r : ℝ) :=
  r*direction (sideProduct f i (f i))*sideProduct f i (trial f i r h)

theorem unscale (f : Fin n → ℝ) (i : Fin n) (h r : ℝ) :
    (monicRow f).eval (trial f i r h)=h*normalized f i h r := by
  rw [root_expansion f i,normalized,trial]
  ring

theorem trial_distance (f : Fin n → ℝ) (i : Fin n) (hh : 0≤t) (hr : 0≤r) :
    |f i-trial f i r t|=t*r := by
  rw [trial,abs_sub_comm,add_sub_cancel_left,abs_mul,abs_mul,direction_one,
    abs_of_nonneg hh,abs_of_nonneg hr,mul_one]

theorem speed_limit (f : Fin n → ℝ) (i : Fin n) (r : ℝ) :
    Tendsto (fun h => normalized f i h r) (𝓝 0) (𝓝 (r*size f i)) := by
  have hc : Continuous (fun h => normalized f i h r) := by
    unfold normalized sideProduct trial
    apply Continuous.mul continuous_const
    apply continuous_finset_prod
    intro j _
    exact (continuous_const.add (continuous_id.mul continuous_const)).sub continuous_const
  have ht : normalized f i 0 r=r*size f i := by
    simp only [normalized,trial,zero_mul,add_zero,mul_assoc,direction_product,size]
  exact ht ▸ hc.tendsto 0

theorem locate_shift (hf : StrictMono f) (i : Fin n)
    (ha : 0≤a) (hl : a*size f i<x) (hu : x<b*size f i) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ y, (monicRow f).eval y=h*x ∧ |f i-y|∈Ioo (h*a) (h*b) := by
  have hab : a<b := lt_of_mul_lt_mul_right (hl.trans hu) (size_positive hf i).le
  have he : ∀ᶠ h : ℝ in 𝓝 0, normalized f i h a<x ∧ x<normalized f i h b :=
    ((speed_limit f i a).eventually_lt tendsto_const_nhds hl).and
      ((speed_limit f i b).eventually_const_lt hu)
  filter_upwards [eventually_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with h hh hs
  have hp : 0<h := hh
  have hc : Continuous (normalized f i h) := by
    unfold normalized
    apply Continuous.mul (continuous_id.mul continuous_const)
    unfold sideProduct trial
    apply continuous_finset_prod
    intro j _
    exact (continuous_const.add (continuous_const.mul
      (continuous_id.mul continuous_const))).sub continuous_const
  obtain ⟨r,hr,hy⟩ := intermediate_value_Ioo hab.le hc.continuousOn hs
  refine ⟨trial f i r h,by rw [unscale,hy],?_⟩
  rw [trial_distance f i hp.le (ha.trans hr.1.le)]
  exact ⟨mul_lt_mul_of_pos_left hr.1 hp,mul_lt_mul_of_pos_left hr.2 hp⟩

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.direction_one
#print axioms Kasumi.InteriorRank.direction_product
#print axioms Kasumi.InteriorRank.size_positive
#print axioms Kasumi.InteriorRank.root_expansion
#print axioms Kasumi.InteriorRank.unscale
#print axioms Kasumi.InteriorRank.trial_distance
#print axioms Kasumi.InteriorRank.speed_limit
#print axioms Kasumi.InteriorRank.locate_shift
