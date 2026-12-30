import ImpactQuadraticOptimum

/-! Strict feasibility alone ensures oriented certificates at both extrema. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}

variable {A : ι → Reading} {f : Plane → ℝ} {τ σ L H : ℝ}


variable {μ p q : ℝ}

theorem descend [Finite ι] (hm : μ ≠ 0) (hv : Strict Z v) :
    ∃ u s, Feasible Z u s ∧ μ*u < μ*v := by
  obtain ⟨s,hs⟩ := hv
  have he (i : ι) : ∀ᶠ a in 𝓝 (0:ℝ), 0 < eval (Z i) (v-μ*a) s := by
    have hc : Continuous (fun a => eval (Z i) (v-μ*a) s) := by unfold eval; fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hs i))
  have hE : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,hf⟩ := (hE.and ((eventually_all.mpr he).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,s,fun i => (hf i).le,by nlinarith only [mul_pos (sq_pos_of_ne_zero hm) ha]⟩

theorem extreme_lt [Finite ι] (hm : μ ≠ 0) (hu : Extreme Z μ u r)
    (hv : Strict Z v) : μ*u < μ*v := by
  obtain ⟨x,y,hy,hx⟩ := descend hm hv
  exact (hu.2 x y hy).trans_lt hx

theorem extreme_stationary [Finite ι] (ht : 0 < t) (hz : Curvature t Z)
    (hm : μ ≠ 0) (hu : Extreme Z μ u r) (hv : Strict Z v) :
    ∃ w, Stationary Z u r w ∧ 0 < μ*mass Z w := by
  have he := extreme_lt hm hu hv
  have hb : Boundary Z u r := ⟨hu.1,fun hs => lt_irrefl _ (extreme_lt hm hu hs)⟩
  obtain ⟨w,hw⟩ := extract hb
  have hd := direction ht.le hz hw hv
  rw [← sub_pos,← mul_sub] at he
  have h := mul_pos he hd
  rw [mul_mul_mul_comm] at h
  exact ⟨_,hw,pos_of_mul_pos_left h (mul_self_nonneg _)⟩

theorem exists_certificate [Finite ι] (ht : 0 < t) (hz : Curvature t Z)
    (hv : Strict Z v) {i : ι} (hd : 0 < μ*(Z i).d) :
    ∃ u r w, Stationary Z u r w ∧ 0 < μ*mass Z w := by
  obtain ⟨u,r,hu⟩ := optimum ht hz hv hd
  exact ⟨_,_,extreme_stationary ht hz (left_ne_zero_of_mul hd.ne') hu hv⟩

theorem sensor_solved [Finite ι] [Nonempty ι] (ht : 0 < t)
    (hv : Strict (sensor t τ σ p q A) v) :
    ∃ L H, Solved (sensor t τ σ p q A) L H := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hz := sensor_curvature t τ σ p q A
  obtain ⟨l,r,w,hl,hl'⟩ := exists_certificate ht hz hv (μ := 1) (i := .inl (i,false))
    (by norm_num [sensor,lower])
  obtain ⟨h,s,z,hh,hh'⟩ := exists_certificate ht hz hv (μ := -1) (i := .inl (i,true))
    (by norm_num [sensor,upper])
  rw [one_mul] at hl'
  rw [neg_one_mul,neg_pos] at hh'
  have hg := pos_of_mul_pos_right (direction ht.le hz hl hv) hl'.le
  have hu := neg_of_mul_pos_right (direction ht.le hz hh hv) hh'.le
  exact ⟨_,_,between ht ((sub_pos.mp hg).trans (sub_neg.mp hu)) hl hh hl' hh'⟩

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.descend
#print axioms Kasumi.Impact.Envelope.Quadratic.extreme_lt
#print axioms Kasumi.Impact.Envelope.Quadratic.extreme_stationary
#print axioms Kasumi.Impact.Envelope.Quadratic.exists_certificate
#print axioms Kasumi.Impact.Envelope.Quadratic.sensor_solved
