import free_launch
import free_bound

/-! A test for any solution on the exchange of kinetic and stored energy.
It uses neither a drift field nor a proposed particle formula. -/
noncomputable section
namespace Kasumi.FreeBoundary.Motion
open Coupled hiding elastic
open Set MeasureTheory

variable {m : Motion} {b : Body} {c T t : ℝ} {v : Vec → Vec}

theorem determinant_zero_gap (hr : m.Regular b c t) (hp : 0 < dilation c t)
    (hg : m.volumeGap b c t = 0) : ∀ᵐ x ∂b.vol, m.J t x = dilation c t ^ 3 := by
  let g := fun x => b.pressure * (m.J t x - dilation c t ^ 3)^2 /
    (m.J t x * dilation c t ^ 6)
  have hi : Integrable g b.vol := by
    apply ((hr.compress.add hr.outside).sub (integrable_const
      (2 * (b.pressure / dilation c t ^ 3)))).congr
    filter_upwards [hr.orientation] with x hx using volume_cost hp hx
  have hz : ∀ᵐ x ∂b.vol, 0 ≤ g x := by
    filter_upwards [hr.orientation] with x hx
    have ha := b.positive
    unfold g
    positivity
  have he := (integral_eq_zero_iff_of_nonneg_ae hz hi).mp
    ((hr.volume_eq hp).symm.trans hg)
  filter_upwards [hr.orientation,he] with x hx h
  have hd := mul_pos hx (pow_pos hp 6)
  change b.pressure * (m.J t x - dilation c t ^ 3)^2 / _ = 0 at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hd.ne')).resolve_left b.positive.ne'))

/-- A lower bound on the scaled relative kinetic energy over the
observation interval controls both elastic and volume energy. No
derivative of the kinetic energy or of the velocity is assumed. -/
theorem transfer_bound (h : m.Balance b c T 0) (hp : ∀ s ∈ Icc 0 T, 0 < dilation c s)
    {B : ℝ} (hk : ∀ s ∈ Icc 0 T, B ≤ dilation c s ^ 2 * m.excess b c s)
    (ht : t ∈ Icc 0 T) :
    m.stored b t + m.volumeGap b c t ≤ (m.gap b c 0 - B) / Virial.weight c t := by
  let q := fun s => -B / dilation c s ^ 2
  have hd (s) (hs : s ∈ Icc 0 T) : ∃ u, HasDerivAt q u s ∧
      u ≤ -2 * rate c s * q s + 0 * (m.excess b c s + q s) := by
    have ho := hp s hs
    refine ⟨_,(hasDerivAt_const s (-B)).div ((dilation_rate c s).pow 2)
      (pow_ne_zero _ ho.ne'),?_⟩
    apply le_of_eq
    norm_num [rate,q]
    field_simp
    ring
  have hn (s) (hs : s ∈ Icc 0 T) : 0 ≤ m.excess b c s + q s := by
    rw [show q s = -(B / dilation c s ^ 2) from neg_div _ _]
    exact sub_nonneg.mpr ((div_le_iff₀ (pow_pos (hp s hs) 2)).mpr
      (by rw [mul_comm]; exact hk s hs))
  have hb : m.gap b c t + q t ≤ (m.gap b c 0 - B) / Virial.weight c t := by
    have he := (h.virial hp).corrected_bound (q := q) hp (le_refl 0) hn hd ht
    have h0 : q 0 = -B := by simp [q,dilation]
    simpa only [gap,h0,sub_eq_add_neg,neg_zero,zero_mul,Real.exp_zero,mul_one] using he
  rw [gap_split] at hb
  linarith only [hb,hn t ht]

theorem no_transfer (h : m.Balance b c T 0) (hp : ∀ s ∈ Icc 0 T, 0 < dilation c s)
    (hs : ∀ x ∈ b.region, m.pos 0 x = x)
    (hk : ∀ s ∈ Icc 0 T, m.excess b c 0 ≤ dilation c s ^ 2 * m.excess b c s)
    (ht : t ∈ Icc 0 T) :
    (∀ᵐ x ∂b.vol, m.J t x = dilation c t ^ 3) ∧ (∀ᵐ x ∂b.shear, m.strain t x = 0) := by
  have hz := h.regular 0 (left_mem_Icc.mpr (ht.1.trans ht.2))
  have hf : ∀ᵐ x ∂b.vol, m.F 0 x = dilation c 0 • eye :=
    gradient_of_eq hz (fun x hx => by simp [hs x hx,dilation])
  obtain ⟨he,hu⟩ := reference_energy hf
  have ha := transfer_bound h hp hk ht
  rw [gap_split,he,hu,add_zero,add_zero,sub_self,zero_div] at ha
  have hr := h.regular t ht
  have hb := hr.volume_nonneg (hp t ht)
  have hc := stored_nonneg (m := m) (b := b) (t := t)
  refine ⟨determinant_zero_gap hr (hp t ht) (by linarith only [ha,hb,hc]),?_⟩
  have h0 : m.stored b t = 0 := by linarith only [ha,hb,hc]
  exact (integral_eq_zero_iff_of_nonneg (fun _ => elastic_nonneg _) hr.strain).mp h0

theorem straight_position (h : m.Balance b c T 0)
    (hs : ∀ x ∈ b.region, m.pos 0 x = x)
    (hv : ∀ s ∈ Icc 0 T, EqOn (m.vel s) v b.region) (ht : t ∈ Icc 0 T) :
    EqOn (m.pos t) ((coast v).pos t) b.region := by
  intro x hx
  let f := fun s => m.pos s x - s • v x
  have hh (s) (hu : s ∈ Icc 0 T) : HasDerivAt f (rate 0 s • f s) s := by
    have hd := (h.regular s hu).kinematic x hx
    rw [hv s hu hx] at hd
    simpa [rate,f] using hd.sub ((hasDerivAt_id' s).smul_const (v x))
  have he := follow (c := 0) (fun _ _ => by simp [dilation]) hh ht
  simp only [f,hs x hx,dilation,zero_mul,add_zero,one_smul,zero_smul,sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

theorem coast_transfer (h : m.Balance b c T 0)
    (hs : ∀ x ∈ b.region, m.pos 0 x = x)
    (hv : ∀ s ∈ Icc 0 T, EqOn (m.vel s) v b.region)
    (ht : t ∈ Icc 0 T) (hp : 0 < dilation c t) :
    m.excess b c 0 = dilation c t ^ 2 * m.excess b c t := by
  have ht₀ := left_mem_Icc.mpr (ht.1.trans ht.2)
  rw [(h.regular 0 ht₀).excess_eq,(h.regular t ht).excess_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [b.mass_inside] with x hx
  rw [hs x hx,hv 0 ht₀ hx,hv t ht hx,straight_position h hs hv ht hx]
  have hz : dilation c t • (v x - rate c t • (coast v).pos t x) = v x - c • x := by
    rw [smul_sub,smul_smul,rate,mul_div_cancel₀ _ hp.ne']
    simp only [coast,smul_add,dilation,add_smul,one_smul,mul_smul]
    abel
  rw [show rate c 0 = c by simp [rate,dilation],← hz]
  simp only [sq,pair,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul]
  ring

end Kasumi.FreeBoundary.Motion
end

#print axioms Kasumi.FreeBoundary.Motion.determinant_zero_gap
#print axioms Kasumi.FreeBoundary.Motion.transfer_bound
#print axioms Kasumi.FreeBoundary.Motion.no_transfer
#print axioms Kasumi.FreeBoundary.Motion.straight_position
#print axioms Kasumi.FreeBoundary.Motion.coast_transfer
