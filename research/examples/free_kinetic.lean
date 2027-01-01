import free_pde

/-! Recover the inertia identity from one spatial mass test. Zero kinetic
excess fixes every occupied velocity, including labels on the outer boundary. -/
noncomputable section
namespace Kasumi.FreeBoundary.Motion
open Coupled Set MeasureTheory

def excess (m : Motion) (b : Body) (c t : ℝ) :=
  m.kinetic b t - rate c t * m.moment b t + (rate c t)^2 * m.inertia b t

theorem sq_c1 : ContDiff ℝ 1 sq := by
  unfold sq pair
  simp only [Fin.sum_univ_three]
  have h (i : Axis) : ContDiff ℝ 1 (fun x : Vec => x i) := contDiff_apply ℝ ℝ i
  have q (i : Axis) := (h i).mul (h i)
  exact (((q 0).add (q 1)).add (q 2)).div_const 2

theorem sq_rate (x v : Vec) : fderiv ℝ sq x v = pair v x := by
  have hx : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have h := ((sq_c1.differentiable le_rfl) (x + (0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt
    (f := fun s : ℝ => x + s • v) 0 hx
  have hv (i : Axis) : HasDerivAt (fun s : ℝ => x i + s * v i) (v i) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i))
  have d := (HasDerivAt.sum (u := Finset.univ) fun i _ => (hv i).mul (hv i)).div_const 2
  have he := h.unique d
  simp only [zero_smul,add_zero,zero_mul,Fin.sum_univ_three] at he
  rw [he,pair,Fin.sum_univ_three]
  ring

theorem sq_pos (v : Vec) : 0 ≤ sq v :=
  div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num)

theorem sq_eq_zero (v : Vec) : sq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hz : ∑ i, v i * v i = 0 := (div_eq_zero_iff.mp h).resolve_right (by norm_num)
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_self_nonneg (v j))).mp hz i (Finset.mem_univ _)
    exact mul_self_eq_zero.mp hi
  · rintro rfl
    simp [sq,pair]

theorem sq_shift (v x : Vec) (r : ℝ) :
    sq (v - r • x) = sq v - r * pair v x + r^2 * sq x := by
  simp only [sq,pair,Fin.sum_univ_three,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable {m : Motion} {b : Body} {c t : ℝ}

theorem inertia_rate (h : m.Mass b t) : HasDerivAt (m.inertia b) (m.moment b t) t := by
  simpa only [inertia,moment,sq_rate] using h sq sq_c1

namespace Regular
theorem excess_eq (h : m.Regular b c t) :
    m.excess b c t = ∫ x, sq (m.vel t x - rate c t • m.pos t x) ∂b.mass := by
  have hv := h.velocity
  have hx := h.position
  have hk : Integrable (fun x => sq (m.vel t x)) b.mass :=
    on_compact_integrable b.compact b.mass_inside (sq_c1.continuous.comp hv)
  have hi : Integrable (fun x => sq (m.pos t x)) b.mass :=
    on_compact_integrable b.compact b.mass_inside (sq_c1.continuous.comp hx)
  have hm : Integrable (fun x => pair (m.vel t x) (m.pos t x)) b.mass := by
    refine on_compact_integrable b.compact b.mass_inside ?_
    simp only [pair,Fin.sum_univ_three]
    fun_prop
  simp only [excess,kinetic,moment,inertia,sq_shift]
  have hs : Integrable (fun x => sq (m.vel t x) - rate c t * pair (m.vel t x) (m.pos t x)) b.mass :=
    hk.sub (hm.const_mul _)
  rw [integral_add hs (hi.const_mul (rate c t ^ 2)),
    integral_sub hk (hm.const_mul _),integral_const_mul,integral_const_mul]

theorem excess_nonneg (h : m.Regular b c t) : 0 ≤ m.excess b c t := by
  rw [h.excess_eq]
  exact integral_nonneg fun _ => sq_pos _

theorem excess_zero (h : m.Regular b c t) :
    m.excess b c t = 0 ↔ ∀ x ∈ b.region, m.vel t x = rate c t • m.pos t x := by
  have hc : Continuous (fun x => sq (m.vel t x - rate c t • m.pos t x)) :=
    sq_c1.continuous.comp (h.velocity.sub (h.position.const_smul _))
  rw [h.excess_eq,integral_eq_zero_iff_of_nonneg (fun x => sq_pos _)
    (on_compact_integrable b.compact b.mass_inside hc)]
  constructor
  · intro hz x hx
    exact sub_eq_zero.mp ((sq_eq_zero _).mp
      (b.detect hc.continuousOn continuousOn_const hz hx))
  · intro hv
    filter_upwards [b.mass_inside] with x hx
    exact (sq_eq_zero _).mpr (sub_eq_zero.mpr (hv x hx))
end Regular

end Kasumi.FreeBoundary.Motion
end
#print axioms Kasumi.FreeBoundary.Motion.sq_c1
#print axioms Kasumi.FreeBoundary.Motion.sq_rate
#print axioms Kasumi.FreeBoundary.Motion.sq_pos
#print axioms Kasumi.FreeBoundary.Motion.sq_eq_zero
#print axioms Kasumi.FreeBoundary.Motion.sq_shift
#print axioms Kasumi.FreeBoundary.Motion.inertia_rate
#print axioms Kasumi.FreeBoundary.Motion.Regular.excess_eq
#print axioms Kasumi.FreeBoundary.Motion.Regular.excess_nonneg
#print axioms Kasumi.FreeBoundary.Motion.Regular.excess_zero
