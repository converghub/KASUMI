import medium_ann_tail

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

open Driven

variable {M b : ℝ} {R V X : ℝ → ℝ}

theorem decreasing (h : RingResolved M b R V) {r : ℝ} (hr : r ∈ Icc (front M) b) :
    deriv V r < 0 := by
  have hp := (h.eqs _ hr).1
  have hu : 2*r ≤ V r := by
    rcases hr.2.eq_or_lt with he|he
    · exact he ▸ h.wall.ge
    · exact (h.forward r ⟨hr.1,he⟩).le
  exact neg_of_mul_neg_right (show r*deriv V r < 0 by linarith [h.compress r hr]) hp.le

theorem coord_bound (h : RingResolved M b R V) {x y : ℝ}
    (hx : x ∈ Icc (front M) b) (hy : y ∈ Icc (front M) b) (he : x ≤ y) :
    2*(y-x) ≤ coord M V y - coord M V x := by
  have hd (u : ℝ) (hu : u ∈ Icc (front M) b) : DifferentiableAt ℝ V u := by
    obtain ⟨_,_,_,_,_,hv,_⟩ := h.eqs _ hu
    exact hv.differentiableAt
  have hv : AntitoneOn V (Icc (front M) b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableWithinAt)
      (fun u hu => (decreasing h (interior_subset hu)).le)
  unfold coord
  linarith [hv hx hy he]

theorem coord_chart (hM : 1 < M) (h : RingResolved M b R V) :
    ∃ X : ℝ → ℝ, MapsTo X (Icc 0 (slip M)) (Icc (front M) b) ∧
      (∀ u ∈ Icc 0 (slip M), coord M V (X u) = u) ∧
      (∀ x ∈ Icc (front M) b, X (coord M V x) = x) ∧
      LipschitzOnWith (1/2) X (Icc 0 (slip M)) ∧ X 0 = front M ∧ X (slip M) = b := by
  have hc : ContinuousOn (coord M V) (Icc (front M) b) := by
    intro x hx
    obtain ⟨_,_,_,_,_,hv,_⟩ := h.eqs _ hx
    exact (continuousAt_const.sub (hv.continuousAt.sub
      (continuousAt_const.mul continuousAt_id))).continuousWithinAt
  have hl : coord M V (front M) = 0 := by simp [coord,h.velocity]
  have hr : coord M V b = slip M := by simp [coord,h.wall]
  have sur (u : ℝ) (hu : u ∈ Icc 0 (slip M)) :
      ∃ x ∈ Icc (front M) b, coord M V x = u :=
    intermediate_value_Icc h.width.le hc (by rwa [hl,hr])
  choose! X hm hi using sur
  have mono : StrictMonoOn (coord M V) (Icc (front M) b) := by
    intro x hx y hy he
    linarith [coord_bound h hx hy he.le]
  have map (x : ℝ) (hx : x ∈ Icc (front M) b) : coord M V x ∈ Icc 0 (slip M) := by
    rw [← hl,← hr]
    exact ⟨mono.monotoneOn (left_mem_Icc.mpr h.width.le) hx hx.1,
      mono.monotoneOn hx (right_mem_Icc.mpr h.width.le) hx.2⟩
  have inv (x : ℝ) (hx : x ∈ Icc (front M) b) : X (coord M V x) = x :=
    mono.injOn (hm _ (map x hx)) hx (hi _ (map x hx))
  have lip : LipschitzOnWith (1/2) X (Icc 0 (slip M)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    norm_num only [Real.dist_eq,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    have h1 := hi x hx
    have h2 := hi y hy
    have ha := abs_le.mp (le_refl |x-y|)
    refine abs_le.mpr ?_
    rcases le_total (X x) (X y) with he|he
    · have ht := coord_bound h (hm x hx) (hm y hy) he
      constructor <;> linarith
    · have ht := coord_bound h (hm y hy) (hm x hx) he
      constructor <;> linarith
  have hn := (slip_pos hM).le
  exact ⟨X,fun _ ha => hm _ ha,hi,inv,lip,
    mono.injOn (hm _ (left_mem_Icc.mpr hn)) (left_mem_Icc.mpr h.width.le)
      ((hi _ (left_mem_Icc.mpr hn)).trans hl.symm),
    mono.injOn (hm _ (right_mem_Icc.mpr hn)) (right_mem_Icc.mpr h.width.le)
      ((hi _ (right_mem_Icc.mpr hn)).trans hr.symm)⟩

def solverRates (M b : ℝ) (R X : ℝ → ℝ) (u : ℝ) :=
  let x := X u
  let W := slip M-u
  let S := tailK M * R x
  let Z := S-W^2
  let D := 4*Z+W*(W-2*x)+S*((W+2*x)/x)
  x ≤ b ∧ 0 < Z ∧ 2*Z < D ∧ 0 < D ∧
  HasDerivWithinAt X (Z/D) (Icc 0 (slip M)) u ∧
  HasDerivWithinAt (fun v => tailK M * R (X v)) (S*(W-2*x+W*((W+2*x)/x))/D) (Icc 0 (slip M)) u

theorem solver_derivative (h : RingResolved M b R V)
    (hm : MapsTo X (Icc 0 (slip M)) (Icc (front M) b))
    (hi : ∀ u ∈ Icc 0 (slip M), coord M V (X u) = u)
    (hc : ContinuousOn X (Icc 0 (slip M))) (u : ℝ) (hu : u ∈ Icc 0 (slip M)) :
    solverRates M b R X u := by
  obtain ⟨hx,_,r,v,hr,hv,h1,h2⟩ := h.eqs _ (hm hu)
  have h3 : v < 0 := hv.deriv ▸ decreasing h (hm hu)
  have h4 : slip M - u = V (X u) - 2*X u := by
    have hh := hi u hu
    unfold coord at hh
    linarith
  have h5 : HasDerivAt (coord M V) (2-v) (X u) := by
    refine ((hv.sub ((hasDerivAt_id' (X u)).const_mul 2)).const_sub (slip M)).congr_deriv ?_
    ring
  have hh := invert_within hu hc hi h5 (by linarith)
  let W := V (X u) - 2*X u
  let S := tailK M * R (X u)
  let Z := S-W^2
  let D := 4*Z+W*(W-2*X u)+S*((W+2*X u)/X u)
  have hz : 0 < Z := sub_pos.mpr (h.sub _ (hm hu))
  have hd : D = (2-v)*Z := by
    unfold D Z S W
    linear_combination (norm := (field_simp; ring)) tailK M*h1 - (V (X u)-2*X u)*h2
  have hs : (tailK M*r)*Z = S*(W-2*X u+W*((W+2*X u)/X u)) := by
    unfold Z S W
    linear_combination (norm := (field_simp; ring)) tailK M*R (X u)*h2 - tailK M*(V (X u)-2*X u)*h1
  dsimp only [solverRates]
  rw [h4]
  have hg : 2*Z < D := by
    rw [hd]
    exact mul_lt_mul_of_pos_right (by linarith : 2 < 2-v) hz
  refine ⟨(hm hu).2,hz,hg,lt_trans (by positivity : 0 < 2*Z) hg,?_,?_⟩
  · change HasDerivWithinAt X (Z/D) _ _
    rw [hd, mul_comm, div_mul_eq_div_div,div_self hz.ne',one_div]
    exact hh
  · refine ((hr.const_mul (tailK M)).comp_hasDerivWithinAt u hh).congr_deriv ?_
    change _ = S*(W-2*X u+W*((W+2*X u)/X u))/D
    rw [hd,← hs,mul_div_mul_right _ _ hz.ne',div_eq_mul_inv]

structure RingChart (M b : ℝ) (R V X : ℝ → ℝ) : Prop where
  inside : MapsTo X (Icc 0 (slip M)) (Icc (front M) b)
  fixed : ∀ u ∈ Icc 0 (slip M), coord M V (X u) = u
  inverse : ∀ x ∈ Icc (front M) b, X (coord M V x) = x
  stable : LipschitzOnWith (1/2) X (Icc 0 (slip M))
  start : X 0 = front M
  finish : X (slip M) = b
  rates : ∀ u ∈ Icc 0 (slip M), solverRates M b R X u

theorem chart (hM : 1 < M) (h : RingResolved M b R V) : ∃ X, RingChart M b R V X := by
  obtain ⟨X,hm,hi,hj,hl,ha,hb⟩ := coord_chart hM h
  exact ⟨X,hm,hi,hj,hl,ha,hb,solver_derivative h hm hi hl.continuousOn⟩

theorem chart_unique {Y : ℝ → ℝ} (hx : RingChart M b R V X) (hy : RingChart M b R V Y) :
    EqOn X Y (Icc 0 (slip M)) := by
  intro u hu
  simpa only [hy.fixed u hu] using hx.inverse _ (hy.inside hu)

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.decreasing
#print axioms Kasumi.FreeBoundary.Medium.Annulus.coord_bound
#print axioms Kasumi.FreeBoundary.Medium.Annulus.coord_chart
#print axioms Kasumi.FreeBoundary.Medium.Annulus.solver_derivative
#print axioms Kasumi.FreeBoundary.Medium.Annulus.chart
#print axioms Kasumi.FreeBoundary.Medium.Annulus.chart_unique
