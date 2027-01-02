import medium_vf_grid_force

/-! A single forward solution for each partition and common loading.
The wall kinematics and all five dissipative powers agree for every mesh. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial
open Set

variable (n : ℕ) {d : LoadModel} {c a κ β : ℝ}
  (hd : ShellPositive d) (hb : 0 < d.b) (hc : 0 < c)

theorem sample_rate (hk : 0 ≤ κ) (a t : ℝ) :
    HasDerivAt (sample n c a κ) (flow (model n hd hb hc hk a) (sample n c a κ t)) t := by
  let S := model n hd hb hc hk a
  let z := sample n c a κ
  have du := hasDerivAt_id' t
  have dq : HasDerivAt (fun r => Q (z r)) (fun i => 2 * H (z t) i) t := by
    apply hasDerivAt_pi.mpr
    intro i
    refine ((((du.pow 2).const_mul c).const_add 1).const_mul (2*node i)).congr_deriv ?_
    norm_num [H, z, sample]
    ring
  have dh : HasDerivAt (fun r => H (z r)) (accel S (z t)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    refine ((du.const_mul (2*c)).mul_const (node i)).congr_deriv ?_
    simp only [S, z, sample_accel, mul_one]
  have dk : HasDerivAt (fun r => K (z r)) (fun i => S.κ i * D (z t) i ^ 2) t := by
    apply hasDerivAt_pi.mpr
    intro i
    refine (((((du.pow 3).const_mul (4*κ*c^2)).div_const 3).const_add
      (a-c*node i)).mul_const ((step n)^2)).congr_deriv ?_
    simp only [z, sample_d, S, model, Nat.cast_ofNat, Nat.reduceSub]
    ring
  exact du.prodMk (dq.prodMk (dh.prodMk dk))

theorem sample_path (ha : c/2 < a) (hk : 0 ≤ κ) (T : ℝ) :
    Path (flow (model n hd hb hc hk a)) (admissible n) (sample n c a κ 0) T
      (sample n c a κ) :=
  ⟨rfl, fun t ht => ⟨sample_good n hc ha hk ht.1, sample_rate n hd hb hc hk a t⟩⟩

/-- Uniqueness is asserted on the forward half-line. No condition on the
sign or amplitude of the prescribed exterior pressure is needed. -/
theorem sample_unique (ha : c/2 < a) (hk : 0 ≤ κ) (hβ : 0 ≤ β) (s : ℝ) :
    Evolution (model n hd hb hc hk a) (sample n c a κ 0) β s (sample n c a κ) ∧
      ∀ y, Evolution (model n hd hb hc hk a) (sample n c a κ 0) β s y →
        EqOn y (sample n c a κ) (Ici 0) := by
  have path := sample_path n hd hb hc ha hk
  have he : Evolution (model n hd hb hc hk a) (sample n c a κ 0) β s (sample n c a κ) :=
    ⟨fun T _ => path T,
      fun t ht => match_power _ rfl (path t) hβ s (right_mem_Icc.mpr ht),
      fun t ht => work_identity _ rfl (path t) hβ s (right_mem_Icc.mpr ht)⟩
  exact ⟨he, fun _ hy => forward_unique _ _ _ _ hy he⟩

def powers (d : LoadModel) (c κ β s t : ℝ) : Fin 5 → ℝ :=
  ![κ * (2*c*t)^2 / (2 * scale c t), shellDrag d (scale c t) (c*t),
    shellLiquid d (scale c t) (c*t), shellSolid d (scale c t) (c*t), β*s^2]

theorem sample_five (hk : 0 ≤ κ) (a β s t : ℝ) :
    five (model n hd hb hc hk a) β s (sample n c a κ t) = powers d c κ β s t := by
  rw [five, sample_heat, sample_q, sample_h]
  rfl

theorem sample_accumulated (hk : 0 ≤ κ) (a β s t : ℝ) (i : Fin 5) :
    accumulated (model n hd hb hc hk a) β s (sample n c a κ) t i =
      ∫ r in (0:ℝ)..t, powers d c κ β s r i := by
  simp only [accumulated, sample_five]

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial
end

#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_path
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_unique
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_five
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Radial.sample_accumulated
