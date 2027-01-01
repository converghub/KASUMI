import free_motion

/-! In the exact continuum flow, interpolating the two nodal values of a
quadratic ramp controls every material label. The knots need not include
the transition at zero. All interpolation is over the reals. -/
noncomputable section
namespace Kasumi.FreeBoundary.Grid
open Coupled Set

def g (y : ℝ) := (max y 0)^2

theorem ramp_rate (y : ℝ) : HasDerivAt g (2 * max y 0) y := by
  have hp : HasDerivAt (fun s : ℝ => s^2) (2*y) y := by
    simpa using ((hasDerivAt_id' y).pow 2)
  have hn := hasDerivAt_const y (0:ℝ)
  rcases lt_trichotomy y 0 with hy|rfl|hy
  · rw [max_eq_right hy.le,mul_zero]
    apply hn.congr_of_eventuallyEq
    filter_upwards [isOpen_Iio.mem_nhds hy] with s hs
    simp [g,max_eq_right ((show s < 0 from hs).le)]
  · simp only [max_self,mul_zero] at hp ⊢
    have hl : HasDerivWithinAt g 0 (Iic 0) 0 := hn.hasDerivWithinAt.congr
      (fun s hs => by simp [g,max_eq_right (show s ≤ 0 from hs)]) (by simp [g])
    have hr : HasDerivWithinAt g 0 (Ici 0) 0 := hp.hasDerivWithinAt.congr
      (fun s hs => by simp [g,max_eq_left (show 0 ≤ s from hs)]) (by simp [g])
    exact (hl.union hr).hasDerivAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  · rw [max_eq_left hy.le]
    apply hp.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hy] with s hs
    simp [g,max_eq_left ((show 0 < s from hs).le)]

theorem g_smooth : ContDiff ℝ 1 g := by
  refine contDiff_one_iff_deriv.mpr ⟨fun y => (ramp_rate y).differentiableAt,?_⟩
  rw [show deriv g = fun y => 2 * max y 0 from funext fun y => (ramp_rate y).deriv]
  fun_prop

def bend : Drift := Drift.transverse g g_smooth

variable {b : Body} {a u y c t T : ℝ} {m : Motion} {x : Vec}

theorem bend_quiet (h : ∀ x ∈ closure b.solid, x 1 < 0) : bend.quiet b := by
  apply Drift.transverse_quiet _ (S := Iio 0) isOpen_Iio h
  intro r hr
  rw [(ramp_rate r).deriv,max_eq_right (le_of_lt hr),mul_zero]

def chord (a u y : ℝ) := ((u-y) * g a + (y-a) * g u) / (u-a)

theorem chord_positive (h : a < u) (ha : 0 ≤ a) (hy : y ∈ Icc a u) :
    chord a u y - g y = (y-a)*(u-y) := by
  simp only [chord,g,max_eq_left ha,max_eq_left (ha.trans h.le),max_eq_left (ha.trans hy.1)]
  have hn := (sub_pos.mpr h).ne'
  field_simp
  ring

theorem chord_error (h : a < u) (hy : y ∈ Icc a u) :
    0 ≤ chord a u y - g y ∧ chord a u y - g y ≤ (y-a)*(u-y) := by
  have hl := sub_nonneg.mpr hy.1
  have hr := sub_nonneg.mpr hy.2
  have hw := sub_pos.mpr h
  rcases le_total 0 a with ha|ha
  · rw [chord_positive h ha hy]
    exact ⟨mul_nonneg hl hr,le_rfl⟩
  rcases le_total u 0 with hu|hu
  · simp only [chord,g,max_eq_right ha,max_eq_right hu,max_eq_right (hy.2.trans hu)]
    simpa using mul_nonneg hl hr
  simp only [chord,g,max_eq_right ha,max_eq_left hu,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
  rcases le_total y 0 with hz|hz
  · rw [max_eq_right hz,zero_pow (by decide : 2 ≠ 0),sub_zero]
    refine ⟨div_nonneg (mul_nonneg hl (sq_nonneg _)) hw.le,(div_le_iff₀ hw).mpr ?_⟩
    rw [mul_assoc,pow_two]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (show u ≤ u-y by linarith) (show u ≤ u-a by linarith) hu hr) hl
  · rw [max_eq_left hz]
    have he : (y-a)*u^2/(u-a)-y^2 = (y-a)*(u-y) - (u-y)*a^2/(u-a) := by
      field_simp
      ring
    refine ⟨sub_nonneg.mpr ((le_div_iff₀ hw).mpr ?_),he.le.trans (sub_le_self _
      (div_nonneg (mul_nonneg hr (sq_nonneg a)) hw.le))⟩
    have hh : 0 ≤ u*y-a*(u+y) :=
      sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg ha (add_nonneg hu hz)).trans (mul_nonneg hu hz))
    linarith only [mul_nonneg hr hh]

theorem cell_bound (h : a < u) (hy : y ∈ Icc a u) :
    |chord a u y - g y| ≤ (u-a)^2 / 4 := by
  obtain ⟨hl,hr⟩ := chord_error h hy
  rw [abs_of_nonneg hl]
  linarith only [hr,sq_nonneg (2*y-u-a)]

theorem cell_sharp (h : a < u) (ha : 0 ≤ a) :
    |chord a u ((a+u)/2) - g ((a+u)/2)| = (u-a)^2 / 4 := by
  have hy : (a+u)/2 ∈ Icc a u := ⟨by linarith,by linarith⟩
  rw [abs_of_nonneg (chord_error h hy).1,chord_positive h ha hy]
  ring

/-- Reconstruct only the nonlinear part. The linear part is exact on
the cell. Positions and velocities use the same two samples. -/
def reconstruct (a u c : ℝ) : Motion :=
  ⟨fun t x => dilation c t • x + t • (Pi.single 0 (chord a u (x 1)) : Vec),
    fun _ x => c • x + Pi.single 0 (chord a u (x 1))⟩

theorem pointwise_error (h : m.Flow b bend c T)
    (hb : ∀ z ∈ closure b.solid, z 1 < 0) (ht : t ∈ Icc 0 T) (hx : x ∈ b.region)
    (a u : ℝ) :
    ‖(reconstruct a u c).pos t x - m.pos t x‖ = t * |chord a u (x 1) - g (x 1)| ∧
    ‖(reconstruct a u c).vel t x - m.vel t x‖ = |chord a u (x 1) - g (x 1)| := by
  have hp := positive_before (h.horizon (bend_quiet hb) ⟨x,hx⟩ (ht.1.trans ht.2)) ht
  obtain ⟨hp',hv⟩ := h.trajectory (bend_quiet hb) ht hp hx
  rw [hp',hv]
  simp only [reconstruct,Drift.flight,Drift.launch,bend,Drift.transverse,Drift.cross,
    add_sub_add_left_eq_sub,← smul_sub,← Pi.single_sub,norm_smul,Pi.norm_single,
    Real.norm_eq_abs,abs_of_nonneg ht.1,and_self]

theorem pointwise_bound (h : m.Flow b bend c T)
    (hb : ∀ z ∈ closure b.solid, z 1 < 0) (ht : t ∈ Icc 0 T) (hx : x ∈ b.region)
    (hw : a < u) (hy : x 1 ∈ Icc a u) :
    ‖(reconstruct a u c).pos t x - m.pos t x‖ ≤ t * (u-a)^2 / 4 ∧
    ‖(reconstruct a u c).vel t x - m.vel t x‖ ≤ (u-a)^2 / 4 := by
  obtain ⟨hp,hv⟩ := pointwise_error h hb ht hx a u
  rw [hp,hv,mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (cell_bound hw hy) ht.1,cell_bound hw hy⟩

theorem pointwise_sharp (h : m.Flow b bend c T)
    (hb : ∀ z ∈ closure b.solid, z 1 < 0) (ht : t ∈ Icc 0 T) (hx : x ∈ b.region)
    (hw : a < u) (ha : 0 ≤ a) (hy : x 1 = (a+u)/2) :
    ‖(reconstruct a u c).pos t x - m.pos t x‖ = t * (u-a)^2 / 4 ∧
    ‖(reconstruct a u c).vel t x - m.vel t x‖ = (u-a)^2 / 4 := by
  obtain ⟨hp,hv⟩ := pointwise_error h hb ht hx a u
  rw [hp,hv,hy,cell_sharp hw ha,mul_div_assoc]
  exact ⟨rfl,rfl⟩

end Kasumi.FreeBoundary.Grid
end

#print axioms Kasumi.FreeBoundary.Grid.ramp_rate
#print axioms Kasumi.FreeBoundary.Grid.g_smooth
#print axioms Kasumi.FreeBoundary.Grid.bend_quiet
#print axioms Kasumi.FreeBoundary.Grid.chord_positive
#print axioms Kasumi.FreeBoundary.Grid.chord_error
#print axioms Kasumi.FreeBoundary.Grid.cell_bound
#print axioms Kasumi.FreeBoundary.Grid.cell_sharp
#print axioms Kasumi.FreeBoundary.Grid.pointwise_error
#print axioms Kasumi.FreeBoundary.Grid.pointwise_bound
#print axioms Kasumi.FreeBoundary.Grid.pointwise_sharp
