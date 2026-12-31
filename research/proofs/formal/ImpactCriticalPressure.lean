import ImpactFold

/-! Constructive classification of the fold. For a fixed shot each
exponent has its own critical pressure. These pressures increase with
the exponent. A contact is on the decreasing or increasing branch
according to an explicit comparison made at the contact pressure. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {a b c : Fluid} {g x : ℝ}

def traceAt (o : Shot) (x g : ℝ) :=
  o.piston + scale o * speed g (halfWidth o) (coord o x)

def traceSlope (o : Shot) (x g : ℝ) :=
  scale o * tilt g (halfWidth o) (coord o x)

theorem trace_eq (ha : Fits o a) (hx : 0 ≤ x) (hd : x ≤ o.d) :
    traceAt o x a.g.γ = response o a x := (rarefaction ha hx hd).symm

theorem regime (ha : Fits o a) : Regime (halfWidth o) a.g.γ :=
  ⟨positive o,a.g.exponent,admissible ha⟩

theorem trace_deriv (hg : g ∈ o.allowed) (hx : 0 ≤ x) (hd : x ≤ o.d) :
    HasDerivAt (traceAt o x) (traceSlope o x g) g :=
  ((tilt_formula (regime (Shot.fits hg)) (in_domain o hx hd).2).const_mul
    (scale o)).const_add o.piston

def critical (ha : Fits o a) := pressure o (turn (regime ha))

theorem critical_location (ha : Fits o a) : critical ha ∈ Ioo 0 (o.d/4) := by
  have k := turn_mem (regime ha)
  have e : pressure o (halfWidth o/2) = o.d/4 := by
    rw [pressure,←mul_div_assoc,width_eq]; ring
  exact ⟨(limits o).2.2.symm.trans_lt (order o k.2),(order o k.1).trans_eq e⟩

theorem critical_order (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ) :
    critical ha < critical hb := order o (turn_order (regime ha) hg)

theorem release_domain (hx : 0 ≤ x) (hd : x < o.d) :
    coord o x ∈ Ioc (-halfWidth o) (halfWidth o) :=
  ⟨(order o).lt_iff_lt.mp (by rw [coordinate,(limits o).1]; exact hd),(in_domain o hx hd.le).2⟩

theorem trace_sign (ha : Fits o a) (hx : 0 ≤ x) (hd : x < o.d) :
    (traceSlope o x a.g.γ < 0 ↔ critical ha < x) ∧
    (traceSlope o x a.g.γ = 0 ↔ critical ha = x) ∧
    (0 < traceSlope o x a.g.γ ↔ x < critical ha) := by
  have k := turn_sign (regime ha) (release_domain hx hd)
  have hp := scale_pos o
  unfold traceSlope critical
  have n (x : ℝ) : scale o * x < 0 ↔ x < 0 :=
    ⟨fun e => neg_of_mul_neg_right e hp.le,mul_neg_of_pos_of_neg hp⟩
  have r (x : ℝ) : 0 < scale o * x ↔ 0 < x :=
    ⟨fun e => pos_of_mul_pos_right e hp.le,mul_pos hp⟩
  rw [n,mul_eq_zero,or_iff_right hp.ne',r,k.1,k.2.1,k.2.2]
  exact ⟨by rw [←(order o).lt_iff_lt,coordinate],
    by rw [←(order o).injective.eq_iff,coordinate,eq_comm],
    by rw [←(order o).lt_iff_lt,coordinate]⟩

theorem straddling_folds (ha : Fits o a) (hb : Fits o b) (hg : a.g.γ < b.g.γ)
    (hx : 0 ≤ x) (hd : x < o.d) (h : response o a x = response o b x) :
    critical ha < x ∧ x < critical hb := by
  rw [rarefaction ha hx hd.le,rarefaction hb hx hd.le,add_right_inj,
    mul_right_inj' (scale_pos o).ne'] at h
  obtain ⟨l,r⟩ := straddles (regime ha) (q := regime hb) hg (release_domain hx hd) h
  exact ⟨(order o l).trans_eq (coordinate _ _),(coordinate _ _).symm.trans_lt (order o r)⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.trace_eq
#print axioms Kasumi.Impact.Echo.regime
#print axioms Kasumi.Impact.Echo.trace_deriv
#print axioms Kasumi.Impact.Echo.critical_location
#print axioms Kasumi.Impact.Echo.critical_order
#print axioms Kasumi.Impact.Echo.release_domain
#print axioms Kasumi.Impact.Echo.trace_sign
#print axioms Kasumi.Impact.Echo.straddling_folds
