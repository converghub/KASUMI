import material_compatible

/-! A rank-one line in the actual three-dimensional energy. The weights
include the reference volume. The linear term is ambient pressure work. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material.Sweep
open Coupled hiding elastic

structure Element where
  F : Mat
  u : Vec
  n : Vec
  k : ℝ
  p : ℝ
  hk : 0 ≤ k
  hp : 0 < p
  hj : 0 < jac F

def J (e : Element) (x : ℝ) := jac (segment e.F (dyad e.u e.n) x)

def root (z : ℝ) := Function.invFun (fun t : ℝ => t^3) z

def W (e : Element) (x : ℝ) :=
  quartic e.k e.p (segment e.F (dyad e.u e.n) x) (root (J e x)) + e.p * J e x

def stress (e : Element) (x : ℝ) :=
  contract (quarticPiola e.k e.p (segment e.F (dyad e.u e.n) x) (root (J e x)))
    (dyad e.u e.n) + e.p * (J e 1 - J e 0)

theorem affine (e : Element) (x : ℝ) : J e x = J e 0 + x*(J e 1 - J e 0) := by
  have hz : J e 0 = jac e.F := by simp [J,segment]
  rw [hz]
  exact det_dyad e.F e.u e.n x

theorem positive (e : Element) : 0 < J e 0 := by
  simpa [J,segment] using e.hj

theorem root_cube (z : ℝ) : (root z)^3 = z := by
  apply Function.invFun_eq (f := fun t : ℝ => t^3) (b := z)
  let a := |z|+1
  have ha : 1 ≤ a := le_add_of_nonneg_left (abs_nonneg z)
  have hh : |z| ≤ a^3 :=
    (show |z| ≤ a^1 by simp [a]).trans (pow_le_pow_right₀ ha (by decide))
  have hneg : -a^3 ≤ z := (neg_le_neg hh).trans (neg_abs_le z)
  have hl : (-a)^3 ≤ z := by rwa [show (-a)^3 = -a^3 by ring]
  obtain ⟨x,_,he⟩ := intermediate_value_Icc (show -a ≤ a by linarith)
    (f := fun t : ℝ => t^3) ((continuous_id.pow 3).continuousOn)
    (show z ∈ Set.Icc ((-a)^3) (a^3) from ⟨hl,(le_abs_self _).trans hh⟩)
  exact ⟨x,he⟩

theorem root_positive {z : ℝ} (h : 0 < z) : 0 < root z := by
  by_contra! hl
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (root z)) hl
  rw [← pow_succ,root_cube] at h₁
  exact not_le_of_gt h h₁

variable {e : Element} {x y : ℝ}

theorem barrier (h : 0 < J e x) : e.p/J e x ≤ W e x := by
  have hc : (root (J e x))^3 = jac (segment e.F (dyad e.u e.n) x) := root_cube _
  have hn := mul_nonneg e.hk (div_nonneg
    (mul_nonneg (matrix_positive (segment e.F (dyad e.u e.n) x)) (excess_nonneg hc)) (by norm_num : (0:ℝ) ≤ 3))
  rw [W,quartic,root_cube]
  exact (le_add_of_nonneg_left hn).trans (le_add_of_nonneg_right (mul_nonneg e.hp.le h.le))

theorem volume_rate (e : Element) (x : ℝ) : HasDerivAt (J e) (J e 1 - J e 0) x := by
  have he : J e = fun y => J e 0 + y*(J e 1 - J e 0) := funext (affine e)
  have hd := (((hasDerivAt_id' x).mul_const (J e 1 - J e 0)).const_add (J e 0))
  simp only [one_mul,← he] at hd
  exact hd

theorem rate (h : 0 < J e x) : HasDerivAt (W e) (stress e x) x := by
  have hd := quartic_rate (j := fun t => root (J e t)) e.k e.p
    (segment_rate e.F (dyad e.u e.n) x) (root_positive h) (fun _ => root_cube _)
  exact hd.add ((volume_rate e x).const_mul e.p)

theorem increment (e : Element) (x y : ℝ) :
    J e y - J e x = (J e 1 - J e 0)*(y-x) := by
  rw [affine e y,affine e x]
  ring

theorem projected (A F H : Mat) (x y : ℝ) :
    contract A (segment F H y - segment F H x) = contract A H * (y-x) := by
  simp only [segment,contract,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem stress_work (e : Element) (x y : ℝ) :
    stress e x * (y-x) = quarticLinear e.k e.p (segment e.F (dyad e.u e.n) x)
      (root (J e x)) (segment e.F (dyad e.u e.n) y - segment e.F (dyad e.u e.n) x)
      (J e y - J e x) + e.p*(J e y - J e x) := by
  have hc : contract (Impact.Solid.cofactor (segment e.F (dyad e.u e.n) x))
      (dyad e.u e.n) = J e 1 - J e 0 := by
    simpa only [J,segment,zero_smul,one_smul,add_zero] using det_line e.F e.u e.n x
  rw [stress,quartic_contract,hc,increment e x y,quarticLinear,quarticLinear,projected]
  ring

theorem support_line (hx : 0 < J e x) (hy : 0 < J e y) :
    stress e x * (y-x) ≤ W e y - W e x := by
  have hl := quartic_lower (F := segment e.F (dyad e.u e.n) x)
    (G := segment e.F (dyad e.u e.n) y) e.hk e.hp.le (root_positive hx) (root_positive hy)
    (root_cube _) (root_cube _)
  have h₀ := le_trans (mul_nonneg (mul_nonneg e.hk (sq_nonneg _)) (matrix_positive _)) hl
  rw [root_cube,root_cube] at h₀
  rw [stress_work,W,W]
  linarith only [h₀]

end Kasumi.FreeBoundary.Material.Sweep
end
#print axioms Kasumi.FreeBoundary.Material.Sweep.affine
#print axioms Kasumi.FreeBoundary.Material.Sweep.positive
#print axioms Kasumi.FreeBoundary.Material.Sweep.root_cube
#print axioms Kasumi.FreeBoundary.Material.Sweep.root_positive
#print axioms Kasumi.FreeBoundary.Material.Sweep.barrier
#print axioms Kasumi.FreeBoundary.Material.Sweep.volume_rate
#print axioms Kasumi.FreeBoundary.Material.Sweep.rate
#print axioms Kasumi.FreeBoundary.Material.Sweep.increment
#print axioms Kasumi.FreeBoundary.Material.Sweep.projected
#print axioms Kasumi.FreeBoundary.Material.Sweep.stress_work
#print axioms Kasumi.FreeBoundary.Material.Sweep.support_line
