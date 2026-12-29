import ImpactEntropicKernel
import ImpactEntropicSwitch

/-! Strong concavity at fixed compression from a three-point chord.
The lower curvature bound applies on the whole open physical domain,
including arbitrarily small effective upstream pressures. It is a
certified bound, with no claim of optimality. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Set Echo

variable {a b c g x t : ℝ}

def primitiveFloor (a b c x t : ℝ) :=
  triple a b c * (2/x) * (x^2*t^3/3-t^5/5)

theorem floor_deriv (a b c x t : ℝ) :
    HasDerivAt (primitiveFloor a b c x) (triple a b c * t^2 * (2*(x^2-t^2)/x)) t := by
  apply ((((((hasDerivAt_id' t).pow 3).const_mul (x^2)).div_const 3).sub
    (((hasDerivAt_id' t).pow 5).div_const 5)).const_mul (triple a b c * (2/x))).congr_deriv
  ring

theorem frozen_deriv (x : ℝ) (hg : 1 < g) (ht : 0 ≤ t) (hs : g*t < 1) :
    HasDerivAt (frozen x g) (slope x g t) t :=
  (J_deriv hg ht hs).const_mul (-(1-g*x))

theorem concavity (p : Three a b c x) :
    triple a b c * (4*x^4/15) ≤ chord a b c (fun g => -F g x) := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 x) :
      HasDerivAt (fun u => delta a b c (frozen x) u - primitiveFloor a b c x u)
        (chord a b c (fun g => slope x g t) - triple a b c * t^2 * (2*(x^2-t^2)/x)) t := by
    have hv : t ∈ Icc (-x) x := ⟨(neg_nonpos.mpr p.left.width.le).trans ht.1,ht.2⟩
    obtain ⟨ha,hb,hc,_⟩ := sizes p hv
    exact (chord_deriv (g := fun g => slope x g t)
      (frozen_deriv x p.left.first ht.1 (sub_pos.mp ha))
      (frozen_deriv x p.right.first ht.1 (sub_pos.mp hb))
      (frozen_deriv x (p.right.first.trans p.right.order) ht.1 (sub_pos.mp hc))).sub
      (floor_deriv a b c x t)
  have hi := weakInc p.left.width.le hd (fun _ ht =>
    sub_nonneg.mpr (slope_floor p (Ioo_subset_Icc_self ht)))
  have e : primitiveFloor a b c x x = triple a b c * (4*x^4/15) := by
    have hx := p.left.width
    unfold primitiveFloor
    field_simp
    ring
  have u : delta a b c (frozen x) 0 = 0 := by simp [delta,chord,frozen,J_zero]
  have v : primitiveFloor a b c x 0 = 0 := by simp [primitiveFloor]
  rw [u,v,sub_zero,e,sub_nonneg] at hi
  simpa only [delta,frozen,neg_mul,F] using hi

theorem raised_middle (p : Three a b c x) :
    min (F a x) (F c x) + 4*x^4/15*((b-a)*(c-b)) ≤ F b x := by
  have h := concavity p
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (p.left.order.trans p.right.order))
  unfold triple chord at h
  linarith only [h,mul_le_mul_of_nonneg_left (min_le_left (F a x) (F c x))
    (sub_nonneg.mpr p.right.order.le),mul_le_mul_of_nonneg_left
      (min_le_right (F a x) (F c x)) (sub_nonneg.mpr p.left.order.le)]

theorem strict_middle (p : Three a b c x) : min (F a x) (F c x) < F b x := by
  have hx := p.left.width
  have h₁ := sub_pos.mpr p.left.order
  have h₂ := sub_pos.mpr p.right.order
  exact (lt_add_of_pos_right _ (by positivity)).trans_le (raised_middle p)

theorem critical_nesting (ha : 1 < a) (hab : a < b) (hbc : b < c) :
    critical (ha.trans hab) hbc < critical ha (hab.trans hbc) ∧
    critical ha (hab.trans hbc) < critical ha hab := by
  have h := critical_range ha (hab.trans hbc)
  have hb := (mul_lt_mul_of_pos_right hbc h.width).trans h.sound
  have p : Three a b c (critical ha (hab.trans hbc)) :=
    ⟨⟨ha,hab,h.width,hb⟩,⟨ha.trans hab,hbc,h.width,h.sound⟩⟩
  have hm := strict_middle p
  have he := (critical_spec ha (hab.trans hbc)).2
  rw [he,min_self] at hm
  exact ⟨(transition (ha.trans hab) hbc h.width h.sound).2.2.mp hm,
    (transition ha hab h.width hb).1.mp (he.trans_lt hm)⟩

def stiffness (o : Shot) := unitFlux o * (4*(halfWidth o)^4/15)
def deficit (o : Shot) (a : Fluid) := -a.production o.d

theorem stiffness_positive (o : Shot) : 0 < stiffness o :=
  mul_pos (unit_positive o) (by have := positive o; positivity)

variable {o : Shot} {u v w : Fluid}

theorem physical_chord (hu : Fits o u) (hv : Fits o v) (hw : Fits o w)
    (hl : u.g.γ < v.g.γ) (hr : v.g.γ < w.g.γ) :
    triple u.g.γ v.g.γ w.g.γ * stiffness o ≤
      (w.g.γ-v.g.γ)*deficit o u + (v.g.γ-u.g.γ)*deficit o w -
        (w.g.γ-u.g.γ)*deficit o v := by
  have p : Three u.g.γ v.g.γ w.g.γ (halfWidth o) := ⟨shapes hv hl,shapes hw hr⟩
  have h := mul_le_mul_of_nonneg_left (concavity p) (unit_positive o).le
  rw [stiffness,deficit,deficit,deficit,production_formula hu,production_formula hv,
    production_formula hw]
  unfold chord at h
  linarith only [h]

theorem physical_middle (hu : Fits o u) (hv : Fits o v) (hw : Fits o w)
    (hl : u.g.γ < v.g.γ) (hr : v.g.γ < w.g.γ) :
    min (u.production o.d) (w.production o.d) +
    stiffness o*((v.g.γ-u.g.γ)*(w.g.γ-v.g.γ)) ≤ v.production o.d := by
  have p : Three u.g.γ v.g.γ w.g.γ (halfWidth o) := ⟨shapes hv hl,shapes hw hr⟩
  rw [stiffness,production_formula hu,production_formula hv,production_formula hw,
    ←mul_min_of_nonneg _ _ (unit_positive o).le, mul_assoc,←mul_add]
  exact mul_le_mul_of_nonneg_left (raised_middle p) (unit_positive o).le

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.floor_deriv
#print axioms Kasumi.Impact.Entropic.frozen_deriv
#print axioms Kasumi.Impact.Entropic.concavity
#print axioms Kasumi.Impact.Entropic.raised_middle
#print axioms Kasumi.Impact.Entropic.strict_middle
#print axioms Kasumi.Impact.Entropic.critical_nesting
#print axioms Kasumi.Impact.Entropic.stiffness_positive
#print axioms Kasumi.Impact.Entropic.physical_chord
#print axioms Kasumi.Impact.Entropic.physical_middle
