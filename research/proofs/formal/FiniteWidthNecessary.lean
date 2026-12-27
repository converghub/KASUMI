import FiniteWidthSufficiency
import FiniteWidthAlternating

/-! Shrinking a saturated interval from its right endpoint forces a sign at the right endpoint. Lagrange interpolation then forces clearance even when the grid was allowed to overlap. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

theorem right_sign (h : x<y)
    (hh : ∀ z∈Ioo x y, A*(p.eval y-p.eval z)≥0) : 0≤A*(derivative p).eval y := by
  by_contra! he
  have ho : {z | A*(derivative p).eval z<0} ∈ 𝓝 y :=
    (isOpen_lt (continuous_const.mul (derivative p).continuous) continuous_const).mem_nhds he
  obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp ho
  obtain ⟨z,hz,hy⟩ := exists_between (max_lt hl h)
  obtain ⟨hlz,hxz⟩ := max_lt_iff.mp hz
  obtain ⟨v,hv,h₀⟩ := mean p hy
  have hn : A*(derivative p).eval v<0 := hs ⟨hlz.trans hv.1,hv.2.trans hu⟩
  have hi := hh z ⟨hxz,hy⟩
  rw [h₀,mul_left_comm] at hi
  exact (not_lt_of_ge hi) (mul_neg_of_pos_of_neg (sub_pos.mpr hy) hn)

theorem signed_le (i : ℕ) (h : |x|≤A) : sign i*x≤A := by
  apply le_trans (le_abs_self _)
  rwa [abs_mul,sign_abs,one_mul]

theorem end_signs (hn : 1≤n) (hr : 0<r) (h : Budget (potential n r) (edge r) 1 1) :
    Zigzag n (fun i => node n r i+1) (field n r) := by
  intro i hi
  have hx := node_inside hn hr hi
  have he := hit hn hr i
  rw [←equation,value_jump] at he
  apply right_sign (lt_add_one _)
  intro z hz
  have hb := signed_le i (h _ z hx.1 hz.1.le (hz.2.le.trans
    (add_le_add_right hx.2 1)) (by linarith only [hz.2]))
  have hs := congrArg (fun t => sign i*t) he
  change sign i*(_-_)=sign i*sign i at hs
  rw [sign_pair] at hs
  linarith only [hs,hb]

theorem signs_force (hn : 1≤n) (hr : 0<r)
    (hs : Zigzag n (fun i => node n r i+1) (field n r)) : clear n r := by
  have ht : (field n r).eval (node n r 1)≤0 := by
    rcases hn.eq_or_lt with he|he
    · subst n
      have hu := hs 0 (by decide)
      rw [node_last le_rfl,field_flip hr,edge,show 1/r+1-1/r=1 by ring,sign,pow_one,
        neg_one_mul,neg_nonpos]
      simpa [sign,node_zero] using hu
    have hu := hs 1 hn
    have hv := target_still hr (by decide : 0<1) he
    rw [←field_equation,value_jump,sub_eq_zero] at hv
    rw [←hv]
    simpa [sign] using hu
  have hg : Rising n (fun i => node n r i+1) :=
    fun _ _ hi hj => add_lt_add_right (node_inc hr hi hj) 1
  have hm : field n r≠0 := by
    intro he
    exact field_leader hn hr (by rw [he,coeff_zero])
  unfold clear
  by_contra! hh
  have he : node n r 1<node n r 0+1 := by
    rw [node_zero,zero_add,node,div_lt_one hr]
    exact hh
  exact (not_lt_of_ge ht) (alternating_outside hg (field_width n r) hs hm he)

theorem necessary (hn : 1≤n) (hr : 0<r) (h : Budget (potential n r) (edge r) 1 1) :
    Active n r := by
  have hs := end_signs hn hr h
  refine (active_iff hn hr).mpr ⟨signs_force hn hr hs,?_⟩
  rw [←endpoint]
  simpa [sign,node_zero] using hs 0 (by omega)

theorem unit_sharp (hn : 1≤n) (hr : 0<r) :
    Budget (potential n r) (edge r) 1 1 ↔ Active n r :=
  ⟨necessary hn hr,sufficient hn hr⟩

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.right_sign
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.signed_le
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.end_signs
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.signs_force
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.necessary
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.unit_sharp
