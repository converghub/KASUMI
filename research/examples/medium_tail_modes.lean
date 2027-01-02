import medium_tail_kernel
import medium_release

/-! Every first omitted pure mode attains half of both factorial
bounds at the end of the slab. The same mode, released from rest in
a quiet system with shear material away from the midplane, produces
a strictly negative initial inertial pairing against every higher
mode of the same parity on one global trajectory. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled hiding elastic
open Material MeasureTheory
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {e : ℕ → H} (he : Orthonormal ℝ e)

theorem shear_mode_value (n : ℕ) (x : Vec) :
    displ (shearSeries he) (e (n+2)) x 1 = (x 0)^(n+2) / ((n+2).factorial:ℝ) := by
  have h1 : ⟪e 1,e (n+2)⟫ = 0 := he.inner_eq_zero (by omega)
  simpa [displ,shearSeries,profile,inner_add_left,real_inner_smul_left,h1] using
    series_coordinate (shear_orth he) n (x 0)

theorem shear_mode_simple (n : ℕ) :
    simple (shearSeries he) (e (n+2)) (fun x => (x 0)^(n+1) / ((n+1).factorial:ℝ)) := by
  have h0 : ⟪e 0,e (n+2)⟫ = 0 := he.inner_eq_zero (by omega)
  have h1 : ⟪e 1,e (n+2)⟫ = 0 := he.inner_eq_zero (by omega)
  intro x i j
  by_cases hj : j = 0
  · by_cases hi : i = 1
    · simpa [grad,shear_basis,slope,hj,hi,inner_add_left,h1] using
        seriesGrad_coordinate (shear_orth he) n (x 0)
    · by_cases hz : i = 0 <;> simp [grad,shear_basis,slope,hj,hi,hz,h0]
  · simp [grad,shear_basis,hj]

theorem shear_mode_witness (N : ℕ) {x : Vec} (hx : x 0 = 1) :
    ∃ w : H, Blind e (Finset.range (N+2)) w ∧ ‖w‖ = 1 ∧
      displ (shearSeries he) w x 1 = 1 / ((N+2).factorial:ℝ) ∧
      grad (shearSeries he) w x 1 0 = 1 / ((N+1).factorial:ℝ) := by
  refine ⟨e (N+2),fun i hi => he.inner_eq_zero (Finset.mem_range.mp hi).ne,
    he.norm_eq_one _,?_,?_⟩
  · rw [shear_mode_value,hx,one_pow]
  · simpa [hx] using shear_mode_simple he N x 1 0

def ratio (n m : ℕ) (x : Vec) :=
  ((x 0)^m)^2 * ((n+1).factorial:ℝ) / ((n+2*m+1).factorial:ℝ)

def modeRate (n : ℕ) (x : Vec) := (x 0)^(n+1) / ((n+1).factorial:ℝ)

theorem shear_mode_test (n m : ℕ) (k p : ℝ) (x : Vec) :
    contract (piola (shearSeries he) k p (e (n+2)) x)
      (spatial (displ (shearSeries he) (e (n+2*m+2))) x) =
      ratio n m x * (k * ((2 + 4/3 * (modeRate n x)^2) * (modeRate n x)^2)) := by
  have hd : modeRate (n+2*m) x = ratio n m x * modeRate n x := by
    unfold modeRate ratio
    rw [show n+2*m+1 = m*2+(n+1) by omega, pow_add,pow_mul]
    field_simp
    ring
  have hn : simple (shearSeries he) (e (n+2)) (modeRate n) := shear_mode_simple he n
  have hm : simple (shearSeries he) (e (n+2*m+2)) (modeRate (n+2*m)) :=
    shear_mode_simple he (n+2*m)
  rw [← shear_point _ hn k p x,grad_displ,grad_displ]
  unfold simple at hn hm
  simp [contract,Fin.sum_univ_three,hn,hm,hd]
  ring

theorem shear_mode_work (b : Body) (hb : 0 < b.shear {x | x 0 ≠ 0}) (n m : ℕ) :
    0 < work (shearSeries he) b (e (n+2)) (e (n+2*m+2)) := by
  simp only [work,shear_mode_test,zero_mul,mul_zero,integral_zero,zero_add,one_mul]
  have hc : Continuous (fun x => ratio n m x *
      ((2 + 4/3 * (modeRate n x)^2) * (modeRate n x)^2)) := by
    unfold ratio modeRate
    fun_prop
  have hi := on_compact_integrable b.compact b.shear_inside hc
  refine (integral_pos_iff_support_of_nonneg (fun x => ?_) hi).mpr ?_
  · unfold ratio
    positivity
  · apply hb.trans_le
    apply measure_mono
    intro x hx
    change x 0 ≠ 0 at hx
    change ratio n m x * ((2 + 4/3 * (modeRate n x)^2) * (modeRate n x)^2) ≠ 0
    have hr : 0 < ratio n m x := div_pos
      (mul_pos (sq_pos_of_ne_zero (pow_ne_zero _ hx)) (by positivity)) (by positivity)
    have hd : modeRate n x ≠ 0 := div_ne_zero (pow_ne_zero _ hx) (by positivity)
    exact mul_ne_zero hr.ne' (mul_ne_zero (by positivity) (pow_ne_zero _ hd))

theorem shear_mode_release (S : System H) (hL : S.L = shearSeries he)
    (hw : ∀ s, S.inlet.wind s = 0) (hm : 0 < S.b.shear {x | x 0 ≠ 0}) (n : ℕ) :
    ∃ x : ℝ → State H, (∀ T : ℝ, 0 ≤ T → Weak S (e (n+2)) 0 T x) ∧
      ∃ a : H, HasDerivAt (fun t => (x t).2.1) a 0 ∧
        ∀ m : ℕ, bilinear S.inertia a (e (n+2*m+2)) < 0 := by
  have hu : UniformVolume S.L S.b := hL.symm ▸ shear_uniform he S.b
  have hs : simple S.L (e (n+2)) (fun x => (x 0)^(n+1) / ((n+1).factorial:ℝ)) := by
    rw [hL]
    exact shear_mode_simple he n
  obtain ⟨x,hx⟩ := uniform_path (S:=S) hu (shear_valid _ hs S.b.region) 0
  have ht := hx 0 le_rfl
  obtain ⟨a,hd,hf⟩ := (ht.2 0 ⟨le_rfl,le_rfl⟩).2.2.1
  rw [ht.1] at hf
  refine ⟨x,hx,a,hd,fun m => ?_⟩
  have htst : bilinear S.inertia a (e (n+2*m+2)) +
      work S.L S.b (e (n+2)) (e (n+2*m+2)) = ⟪applied S 0 0,e (n+2*m+2)⟫ :=
    hf (e (n+2*m+2))
  rw [quiet_force S hw,inner_zero_left] at htst
  have hwk := shear_mode_work he S.b hm n m
  rw [← hL] at hwk
  linarith only [htst,hwk]

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.shear_mode_value
#print axioms Kasumi.FreeBoundary.Medium.Tail.shear_mode_simple
#print axioms Kasumi.FreeBoundary.Medium.Tail.shear_mode_witness
#print axioms Kasumi.FreeBoundary.Medium.Tail.shear_mode_test
#print axioms Kasumi.FreeBoundary.Medium.Tail.shear_mode_work
#print axioms Kasumi.FreeBoundary.Medium.Tail.shear_mode_release
