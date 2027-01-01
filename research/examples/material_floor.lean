import material_cell

/-! Necessary consistency tests for cell observations. Integrability of
each individual quadratic term is not assumed. -/
noncomputable section
namespace Kasumi.FreeBoundary.Material
open Coupled hiding elastic
open MeasureTheory

def cellFloor (c : Cell) (W : Vec) (A : Mat) (J : ℝ) :=
  let m := c.μ.real Set.univ
  let dw := W - m • c.v
  let da := A - m • c.F
  c.ρ/(2*m) * rowPair dw dw +
    c.k*(2*contract c.F c.F/3 - c.j^2)/m * contract da da +
    c.p*(J-m*c.j^3)^2/(J*c.j^6)

def cellMinimum (c : Cell) (W : Vec) (J : ℝ) :=
  let m := c.μ.real Set.univ
  c.ρ/(2*m) * rowPair W W + c.p*m^2/J

def CellMinorant (μ : Measure Vec) (f : Vec → ℝ) (a : ℝ) : Prop :=
  ∃ g, CellMoment μ g a ∧ ∀ᵐ x ∂μ, g x ≤ f x

variable {μ : Measure Vec} {f g : Vec → ℝ} {a b s : ℝ}

theorem minor_integral (h : CellMinorant μ f a) (hf : Integrable f μ) :
    a ≤ ∫ x, f x ∂μ := by
  obtain ⟨u,hu,hle⟩ := h
  exact hu.2.ge.trans (integral_mono_ae hu.1 hf hle)

theorem minor_scale (hs : 0 ≤ s) (h : CellMinorant μ f a) :
    CellMinorant μ (fun x => s*f x) (s*a) := by
  obtain ⟨u,hu,hle⟩ := h
  exact ⟨_,cell_moment_scale s hu, hle.mono fun _ h => mul_le_mul_of_nonneg_left h hs⟩

theorem minor_add (h : CellMinorant μ f a) (q : CellMinorant μ g b) :
    CellMinorant μ (fun x => f x + g x) (a+b) := by
  obtain ⟨u,hu,hle⟩ := h
  obtain ⟨v,hv,hge⟩ := q
  refine ⟨_,cell_moment_add hu hv,?_⟩
  filter_upwards [hle,hge] with x hx hy
  exact add_le_add hx hy

theorem minor_sum {u : Axis → Vec → ℝ} {z : Vec}
    (h : ∀ i, CellMinorant μ (u i) (z i)) :
    CellMinorant μ (fun x => ∑ i, u i x) (∑ i, z i) := by
  unfold CellMinorant at h
  choose v hv hle using h
  refine ⟨_,cell_moment_sum hv,?_⟩
  filter_upwards [ae_all_iff.mpr hle] with x hx
  exact Finset.sum_le_sum fun i _ => hx i

theorem minor_ratio (hf : CellMoment μ f a) (hg : CellMoment μ g b)
    (hb : 0 < b) (hp : ∀ᵐ x ∂μ, 0 < g x) :
    CellMinorant μ (fun x => (f x)^2/g x) (a^2/b) := by
  have h := cell_moment_sub (cell_moment_scale (2*(a/b)) hf)
    (cell_moment_scale ((a/b)^2) hg)
  rw [show 2*(a/b)*a - (a/b)^2*b = a^2/b by field_simp; ring] at h
  refine ⟨_,h,?_⟩
  filter_upwards [hp] with x hx
  apply (le_div_iff₀ hx).mpr
  linarith only [sq_nonneg (f x - a/b*g x)]

theorem minor_square [IsFiniteMeasure μ] (hm : 0 < μ.real Set.univ)
    (h : CellMoment μ f a) :
    CellMinorant μ (fun x => f x * f x) (a*a/μ.real Set.univ) := by
  have ho := cell_moment_const (μ := μ) 1
  rw [mul_one] at ho
  simpa only [div_one,pow_two] using minor_ratio h ho hm
    (Filter.Eventually.of_forall fun _ => zero_lt_one)

theorem minor_velocity [IsFiniteMeasure μ] {w : Vec → Vec} {W : Vec}
    (hm : 0 < μ.real Set.univ) (hw : ∀ i, CellMoment μ (fun x => w x i) (W i)) :
    CellMinorant μ (fun x => rowPair (w x) (w x)) (rowPair W W / μ.real Set.univ) := by
  simp only [rowPair,Finset.sum_div]
  exact minor_sum fun i => minor_square hm (hw i)

variable {c : Cell} [IsFiniteMeasure c.μ] {W : Vec} {A : Mat} {J : ℝ}

theorem cell_floor (h : CellDomain c) (he : Integrable (cellEnergy c) c.μ)
    (hm : 0 < c.μ.real Set.univ) (hp : 0 < J)
    (hw : ∀ i, CellMoment c.μ (fun x => c.w x i) (W i))
    (hG : ∀ i l, CellMoment c.μ (fun x => c.G x i l) (A i l))
    (hJ : CellMoment c.μ (fun x => (c.r x)^3) J) :
    cellFloor c W A J ≤ ∫ x, cellError c x ∂c.μ := by
  let m := c.μ.real Set.univ
  have hd : CellMinorant c.μ (fun x => rowPair (c.w x-c.v) (c.w x-c.v))
      (rowPair (W-m • c.v) (W-m • c.v)/m) := by
    apply minor_velocity hm
    exact fun i => cell_moment_sub (hw i) (cell_moment_const _)
  have ha : CellMinorant c.μ (fun x => contract (c.G x-c.F) (c.G x-c.F))
      (contract (A-m • c.F) (A-m • c.F)/m) := by
    simp only [contract,Finset.sum_div,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact minor_sum fun i => minor_sum fun l => minor_square hm
      (cell_moment_sub (hG i l) (cell_moment_const _))
  have hv := minor_ratio (cell_moment_sub hJ (cell_moment_const (c.j^3))) hJ hp
    (h.field.mono fun _ hx => pow_pos hx.1 3)
  have hs : 0 ≤ 2*contract c.F c.F/3 - c.j^2 := by
    have hx := excess_nonneg h.volume
    unfold excess at hx
    linarith only [hx,sq_nonneg c.j]
  have ht := minor_add (minor_add (minor_scale (div_nonneg h.density.le (by norm_num : (0:ℝ) ≤ 2)) hd)
    (minor_scale (mul_nonneg h.stiffness hs) ha))
    (minor_scale (div_nonneg h.pressure (pow_nonneg h.positive.le 6)) hv)
  refine minor_integral ?_ (cell_integrable h he (cell_prediction hw hG hJ).1)
  convert ht using 1
  · funext x
    unfold cellError
    ring
  · unfold cellFloor m
    ring

theorem cell_minimum (h : CellDomain c) (he : Integrable (cellEnergy c) c.μ)
    (hm : 0 < c.μ.real Set.univ) (hp : 0 < J)
    (hw : ∀ i, CellMoment c.μ (fun x => c.w x i) (W i))
    (hJ : CellMoment c.μ (fun x => (c.r x)^3) J) :
    cellMinimum c W J ≤ ∫ x, cellEnergy c x ∂c.μ := by
  have hv := minor_ratio (cell_moment_const 1) hJ hp
    (h.field.mono fun _ hx => pow_pos hx.1 3)
  have ht := minor_add (minor_scale (div_nonneg h.density.le (by norm_num : (0:ℝ) ≤ 2))
    (minor_velocity hm hw)) (minor_scale h.pressure hv)
  obtain ⟨u,hu,hx⟩ := ht
  refine minor_integral ⟨u,?_,?_⟩ he
  · convert hu using 1
    unfold cellMinimum
    ring
  · filter_upwards [hx,h.field] with x hl hr
    have hk := mul_nonneg h.stiffness (div_nonneg
      (mul_nonneg (matrix_positive (c.G x)) (excess_nonneg hr.2)) (by norm_num : (0:ℝ) ≤ 3))
    unfold cellEnergy quartic
    rw [one_pow,← mul_div_assoc,mul_one] at hl
    exact hl.trans (add_le_add le_rfl (le_add_of_nonneg_left hk))

/-- Both rejection tests use necessary conditions on the same observations. -/
theorem cell_consistency (h : CellDomain c) (he : Integrable (cellEnergy c) c.μ)
    (hm : 0 < c.μ.real Set.univ) (hp : 0 < J)
    (hw : ∀ i, CellMoment c.μ (fun x => c.w x i) (W i))
    (hG : ∀ i l, CellMoment c.μ (fun x => c.G x i l) (A i l))
    (hJ : CellMoment c.μ (fun x => (c.r x)^3) J)
    {upper : ℝ} (hu : (∫ x, cellEnergy c x ∂c.μ) ≤ upper) :
    max (cellMinimum c W J) (cellObservation c W A J + cellFloor c W A J) ≤ upper := by
  refine max_le ((cell_minimum h he hm hp hw hJ).trans hu) ?_
  rw [add_comm,← le_sub_iff_add_le]
  exact (cell_floor h he hm hp hw hG hJ).trans (cell_bound_from_moments h he hu hw hG hJ)

end Kasumi.FreeBoundary.Material
end
#print axioms Kasumi.FreeBoundary.Material.minor_integral
#print axioms Kasumi.FreeBoundary.Material.minor_scale
#print axioms Kasumi.FreeBoundary.Material.minor_add
#print axioms Kasumi.FreeBoundary.Material.minor_sum
#print axioms Kasumi.FreeBoundary.Material.minor_ratio
#print axioms Kasumi.FreeBoundary.Material.minor_square
#print axioms Kasumi.FreeBoundary.Material.minor_velocity
#print axioms Kasumi.FreeBoundary.Material.cell_floor
#print axioms Kasumi.FreeBoundary.Material.cell_minimum
#print axioms Kasumi.FreeBoundary.Material.cell_consistency
