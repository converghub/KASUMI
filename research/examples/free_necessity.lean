import free_jac

/-! A rigidity test for straight particle paths. The identity momentum
probe forces zero integrated shear energy at any positive scale.
For this drift class the determinant and trace then fix the full
deformation gradient on the shear measure. -/
noncomputable section
namespace Kasumi.FreeBoundary.Drift
open Coupled hiding elastic
open Set MeasureTheory

theorem contract_self_zero {A : Mat} (h : contract A A = 0) : A = 0 := by
  unfold contract at h
  have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).mp h
  funext i j
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    mul_self_nonneg _)).mp (hs i (Finset.mem_univ i)) j (Finset.mem_univ j))

/-- Zero shear energy fixes the mean squared stretch via the determinant. -/
theorem mean_stretch {F : Mat} {r : ℝ} (he : elastic F = 0) (hj : jac F = r^3) :
    trace (gram F F) / 3 = r^2 := by
  let k := trace (gram F F) / 3
  have hz := contract_self_zero ((div_eq_zero_iff.mp he).resolve_right (by norm_num))
  have hg : gram F F = k • eye := by
    funext i j
    exact sub_eq_zero.mp (congrFun (congrFun hz i) j)
  have hk : (Matrix.of F).transpose * Matrix.of F = k • Matrix.of eye := by
    change Matrix.of (gram F F) = _
    rw [hg]
    rfl
  have h := congrArg Matrix.det hk
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_smul,matrix_eye,Matrix.det_one,mul_one] at h
  change jac F * jac F = k ^ 3 at h
  rw [hj] at h
  apply (show Odd (3 : ℕ) from ⟨1,rfl⟩).pow_inj.mp
  change k^3 = _
  rw [← h]
  ring

theorem no_shear {F : Mat} {r : ℝ} (he : elastic F = 0) (hj : jac F = r^3)
    (ht : trace F = 3*r) : F = r • eye := by
  have hg := mean_stretch he hj
  apply sub_eq_zero.mp
  apply contract_self_zero
  have hs : contract (F - r • eye) (F - r • eye) =
      trace (gram F F) - 2*r*trace F + 3*r^2 := by
    simp [contract,trace,gram,eye,Fin.sum_univ_three]
    ring
  rw [hs,ht]
  linarith only [hg]

variable {b : Body} {d : Drift} {c t T : ℝ}

/-- For straight paths the transport term alone differentiates the
momentum integral. The difference determines the entire shear energy. -/
theorem straight_stored (h : (d.flight c).Momentum b c t) (hp : 0 < dilation c t) :
    (d.flight c).stored b t = 0 := by
  have hm := (h id contDiff_id).2.2
  have ht : (d.flight c).traction b c id t = fun _ => 0 := by
    funext x
    rw [Motion.traction,Motion.compression,flight_J d c t hp,flight_ambient b d c t hp,
      sub_self,zero_mul]
  rw [ht,integral_zero,add_zero] at hm
  simp only [Motion.tension_id,integral_const_mul,Motion.transport,flight_position] at hm
  have he := hm.unique (line_vector b (d.launch_continuous c) t (f := id) contDiff_id)
  change _ - 4 * (d.flight c).stored b t = _ at he
  exact (mul_eq_zero.mp (sub_eq_self.mp he)).resolve_left (by norm_num)

/-- A single observation time suffices. Neither a prior energy bound
nor the energy inequality is needed for this necessary condition. -/
theorem straight_necessary_at (h : (d.flight c).Momentum b c T)
    (ht : T ≠ 0) (hp : 0 < dilation c T) :
    ∀ᵐ x ∂b.shear, spatial d.U x = 0 := by
  have hs : (∫ x, (d.flight c).tension id T x ∂b.shear) = 0 := by
    simp only [Motion.tension_id,integral_const_mul]
    exact mul_eq_zero_of_right 4 (straight_stored h hp)
  have hn : 0 ≤ (d.flight c).tension id T := fun x => by
    rw [Motion.tension_id]
    exact mul_nonneg (by norm_num) (elastic_nonneg _)
  have he := (integral_eq_zero_iff_of_nonneg hn (h id contDiff_id).1).mp hs
  filter_upwards [he] with x hx
  rw [Motion.tension_id,Pi.zero_apply] at hx
  have hx' := (mul_eq_zero.mp hx).resolve_left (by norm_num)
  have hj := d.flight_J c T hp x
  have ha : trace ((d.flight c).F T x) = 3 * dilation c T := by
    rw [d.flight_F]
    have e : trace (dilation c T • eye + T • spatial d.U x) =
        3 * dilation c T + T * trace (spatial d.U x) := by
      simp [trace,eye,Fin.sum_univ_three]
      ring
    rw [e,d.div,mul_zero,add_zero]
  have hf := no_shear (F := (d.flight c).F T x) hx' hj ha
  rw [flight_F] at hf
  exact (smul_eq_zero.mp (add_eq_left.mp hf)).resolve_left ht

theorem straight_necessary (h : (d.flight c).Balance b c T 0)
    (ht : 0 < T) (hp : 0 < dilation c T) :
    ∀ᵐ x ∂b.shear, spatial d.U x = 0 :=
  straight_necessary_at (h.momentum T (right_mem_Icc.mpr ht.le)) ht.ne' hp

end Kasumi.FreeBoundary.Drift
end
#print axioms Kasumi.FreeBoundary.Drift.contract_self_zero
#print axioms Kasumi.FreeBoundary.Drift.mean_stretch
#print axioms Kasumi.FreeBoundary.Drift.no_shear
#print axioms Kasumi.FreeBoundary.Drift.straight_stored
#print axioms Kasumi.FreeBoundary.Drift.straight_necessary_at
#print axioms Kasumi.FreeBoundary.Drift.straight_necessary
