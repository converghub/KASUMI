import medium_ann_xsign
import medium_ann_ssign
import medium_ann_midsign
import medium_ann_chart
import medium_acc_cover

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

open Driven

theorem quadratic_between {l r z : ℝ} (f : ℝ → ℝ) (m : ℝ) (hl : l ≤ z) (hr : z ≤ r)
    (ha : 0 < f l) (hb : 0 < f r) (hc : 0 < m)
    (he : (r-z)^2*f l + (z-l)^2*f r + (r-z)*(z-l)*m = (r-l)^2*f z) : 0 < f z := by
  rcases hl.eq_or_lt with h|h
  · rwa [← h]
  have hp := sub_pos.mpr h
  have hq := sub_nonneg.mpr hr
  have hi : 0 < (r-z)^2*f l + (z-l)^2*f r + (r-z)*(z-l)*m := by positivity
  rw [he] at hi
  exact pos_of_mul_pos_right hi (sq_nonneg _)

variable {b : ℝ} {R V X : ℝ → ℝ}

theorem box_two (h : RingResolved 2 b R V) (hc : RingChart 2 b R V X) :
    ∀ u ∈ Icc (0:ℝ) 1, xl u < X u ∧ X u < xu u ∧
      sl u < tailK 2 * R (X u) ∧ tailK 2 * R (X u) < su u := by
  let S := fun v => tailK 2 * R (X v)
  have hm : slip 2 = 1 := by norm_num [slip,ratio]
  have hd (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      0 < cylinder u (X u) (S u) ∧
      HasDerivWithinAt X (X u*(S u-(1-u)^2)/cylinder u (X u) (S u)) (Icc 0 1) u ∧
      HasDerivWithinAt S (S u*(X u*(1-u-2*X u)+(1-u)*(1-u+2*X u))/cylinder u (X u) (S u)) (Icc 0 1) u := by
    have he := hc.rates u (by rw [hm]; exact hu)
    unfold solverRates at he
    rw [hm] at he
    have hp := (h.eqs _ (hc.inside (by rw [hm]; exact hu))).1
    let D := 4*(S u-(1-u)^2)+(1-u)*(1-u-2*X u)+S u*((1-u+2*X u)/X u)
    have hD : 0 < D := he.2.2.2.1
    have hq : cylinder u (X u) (S u) = X u*D := by
      unfold cylinder D
      field_simp
      ring
    rw [hq]
    refine ⟨mul_pos hp hD,he.2.2.2.2.1.congr_deriv ?_,he.2.2.2.2.2.congr_deriv ?_⟩
    · exact (mul_div_mul_left _ _ hp.ne').symm
    · change S u*(1-u-2*X u+(1-u)*((1-u+2*X u)/X u))/D = _
      field_simp
      ring_nf
      exact Or.inl trivial
  have cx : ContinuousOn X (Icc 0 1) := fun u hu => (hd u hu).2.1.continuousWithinAt
  have cs : ContinuousOn S (Icc 0 1) := fun u hu => (hd u hu).2.2.continuousWithinAt
  have hi : X 0 = 1/8 := by rw [hc.start,front,hm]
  have hj : S 0 = 5/2 := by simp only [S,hc.start,h.density]; norm_num [tailK,tailP,ratio]
  have bound := inward_box (f1 := fun u => xl u-X u) (f2 := fun u => X u-xu u)
    (f3 := fun u => sl u-S u) (f4 := fun u => S u-su u)
    (by norm_num [xl,hi]) (by norm_num [xu,hi]) (by norm_num [sl,hj]) (by norm_num [su,hj])
    ((show Continuous xl from continuous_iff_continuousAt.mpr
      fun u => (xl_rate u).continuousAt).continuousOn.sub cx)
    (cx.sub (fun u _ => (xu_rate u).continuousAt.continuousWithinAt))
    ((show Continuous sl from continuous_iff_continuousAt.mpr
      fun u => (sl_rate u).continuousAt).continuousOn.sub cs)
    (cs.sub (fun u _ => (su_rate u).continuousAt.continuousWithinAt)) (by
    intro u hu h1 h2 h3 h4
    have hu' := Ioc_subset_Icc_self hu
    obtain ⟨hd',hx,hs⟩ := hd u hu'
    simp only [sub_nonpos] at h1 h2 h3 h4
    simp only [sub_eq_zero]
    refine ⟨fun he => ⟨_,sub_neg.mpr ((lt_div_iff₀ hd').mpr ?_),
      (xl_rate u).hasDerivWithinAt.sub hx⟩,
      fun he => ⟨_,sub_neg.mpr ((div_lt_iff₀ hd').mpr ?_),
        hx.sub (xu_rate u).hasDerivWithinAt⟩,
      fun he => ⟨_,sub_neg.mpr ((lt_div_iff₀ hd').mpr ?_),
        (sl_rate u).hasDerivWithinAt.sub hs⟩,
      fun he => ⟨_,sub_neg.mpr ((div_lt_iff₀ hd').mpr ?_),
        hs.sub (su_rate u).hasDerivWithinAt⟩⟩
    · rw [← he]
      apply sub_neg.mp
      exact neg_pos.mp (linear_between (fun s => -xFlux u (xl u) s (xlv u)) h3 h4
        (neg_pos.mpr (xl_at_sl u hu')) (neg_pos.mpr (xl_at_su u hu'))
        (by unfold xFlux cylinder; ring))
    · rw [he]
      exact sub_pos.mp (linear_between (fun s => xFlux u (xu u) s (xuv u)) h3 h4
        (xu_at_sl u hu') (xu_at_su u hu') (by unfold xFlux cylinder; ring))
    · rw [← he]
      apply sub_neg.mp
      exact neg_pos.mp (quadratic_between (fun x => -sFlux u x (sl u) (slv u)) _ h1 h2
        (neg_pos.mpr (sl_at_xl u hu')) (neg_pos.mpr (sl_at_xu u hu'))
        (neg_pos.mpr (sl_middle u hu')) (by unfold middle sFlux cylinder; ring))
    · rw [he]
      exact sub_pos.mp (quadratic_between (fun x => sFlux u x (su u) (suv u)) _ h1 h2
        (su_at_xl u hu') (su_at_xu u hu') (su_middle u hu') (by unfold middle sFlux cylinder; ring)))
  simpa only [sub_neg,S] using bound

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.quadratic_between
#print axioms Kasumi.FreeBoundary.Medium.Annulus.box_two
