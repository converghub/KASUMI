import ImpactBlockingBalance

/-! Every positive-denominator table has a width certificate for every positive
curvature time, even when the signed optimum is zero or negative. A good table
and an unmeasured state are needed only for the interpretation as caloric risk. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

open Receipt

variable {n : ℕ} {D t p q : ℤ} {data : List Receipt.Row} {l r : Fin data.length}

structure Certificate (n : ℕ) where
  point : Trial
  lower : Fin n
  upper : Fin n
  support : Surd.Obstruction n

def check (D t p q : ℤ) (data : List Receipt.Row) (l r : Fin data.length)
    (c : Certificate data.length) :=
  let V := widthCode D t p q data l r
  decide (0 < D ∧ 0 < t ∧ 0 < c.point.E) &&
    minScan V c.point c.lower c.upper && balance V c.point c.support

def scoreOf (c : Certificate n) : ℝ := value c.point.E c.point.U
def quoteOf (c : Certificate n) := prices c.point
def multipliers (c : Certificate n) := factors c.support

variable {c : Certificate data.length}

theorem check_iff :
    check D t p q data l r c = true ↔
    (0 < D ∧ 0 < t ∧ 0 < c.point.E) ∧
    Minima (value D t) (table D data r).τ (table D data l).s (table D data)
      (quoteOf c) c.lower c.upper ∧
    Stationary (widths D t p q data l r) (scoreOf c) (quoteOf c) (multipliers c) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hc,h1⟩,h2⟩
    have hv := width_code hc.1 t p q data l r
    obtain ⟨hm,hf⟩ := (min_scan_iff hc.1 hc.2.2 hv).mp h1
    exact ⟨hc,hm,(balance_iff hc.1 hc.2.2 hv hf).mp h2⟩
  rintro ⟨hc,hm,h⟩
  have hv := width_code hc.1 t p q data l r
  exact ⟨⟨hc,(min_scan_iff hc.1 hc.2.2 hv).mpr ⟨hm,h.feasible⟩⟩,
    (balance_iff hc.1 hc.2.2 hv h.feasible).mpr h⟩

theorem sound (h : check D t p q data l r c = true) :
    Stationary (widths D t p q data l r) (scoreOf c) (quoteOf c) (multipliers c) :=
  (check_iff.mp h).2.2

theorem point_exists {u : ℝ} {r : Quote} (hu : u ∈ rationals) (hr : quoteOver rationals r) :
    ∃ v : Trial, 0 < v.E ∧ value v.E v.U = u ∧ prices v = r := by
  obtain ⟨E,a,b,c,hE,ha,hb,hc⟩ := common_denominator hu hr.1 hr.2
  have hE' : 0 < (E:ℝ) := Int.cast_pos.mpr hE
  refine ⟨⟨E,a,b,c⟩,hE,?_⟩
  simp only [prices,value,ha,hb,hc,mul_div_cancel_left₀ _ hE'.ne',Prod.mk.eta,and_self]

theorem support_exists {Z : Surd.Cut n → Quadratic.Row} {u : ℝ} {r : Quote}
    {w : Weights (Surd.Cut n)} (h : Stationary Z u r w) (hw : weightOver rationals w) :
    ∃ z : Surd.Obstruction n, Stationary Z u r (factors z) := by
  obtain ⟨E,a,b,c,hE,ha,hb,hc⟩ := common_denominator hw.1 hw.2.1 hw.2.2
  have hE' : 0 < (E:ℝ) := Int.cast_pos.mpr hE
  refine ⟨packet w a b c,h.feasible,?_,?_,?_,h.ei,h.ej,h.ek,?_,?_⟩ <;>
    simp only [factors,packet,ha,hb,hc]
  · exact mul_pos hE' h.ha
  · exact mul_pos hE' h.hb
  · exact mul_pos hE' h.hc
  · linear_combination (E:ℝ)*h.hx
  linear_combination (E:ℝ)*h.hy

theorem certificate_exists (hD : 0 < D) (ht : 0 < t)
    (p q : ℤ) (data : List Receipt.Row) (l r : Fin data.length) :
    ∃ c, check D t p q data l r c = true := by
  letI : Nonempty (Fin data.length) := ⟨l⟩
  obtain ⟨u,s,w,h,hu,hs,hw⟩ := peak_over (input_in D t p q data l r) (value_pos hD ht)
  obtain ⟨v,hv,rfl,rfl⟩ := point_exists hu hs
  obtain ⟨z,hz⟩ := support_exists h hw
  obtain ⟨i,j,hm⟩ := minima (value D t) (table D data r).τ (table D data l).s
    (table D data) (prices v)
  exact ⟨⟨v,i,j,z⟩,check_iff.mpr ⟨⟨hD,ht,hv⟩,hm,hz⟩⟩

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.check_iff
#print axioms Kasumi.Impact.Envelope.Blocking.sound
#print axioms Kasumi.Impact.Envelope.Blocking.point_exists
#print axioms Kasumi.Impact.Envelope.Blocking.support_exists
#print axioms Kasumi.Impact.Envelope.Blocking.certificate_exists
