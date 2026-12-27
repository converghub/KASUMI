import PressureExactTwo

/-! Exact families cover a prescribed rational peak of arbitrary denominator and a unique irrational peak with irrational value. In the latter case every rational threshold is decided strictly. -/
namespace Kasumi.PressureExact
open PressureWork

def tuned (x : ℚ) := two (1/(2+x)) (1/(2+x))
def exactThreshold (x : ℚ) := x^2/(2*(2+x)^2)

theorem any_contact (x : ℚ) (hx : (x:ℝ) ∈ Domain) :
    PeakAt (objective (tuned x)) x ∧
    (∀ b ∈ Domain, PeakAt (objective (tuned x)) b → b=x) ∧
    objective (tuned x) x = exactThreshold x := by
  have h : (((1/(2+x):ℚ):ℝ)^2+((1/(2+x):ℚ):ℝ)^2)/2=1/(2+(x:ℝ))^2 := by
    push_cast
    rw [div_pow,one_pow]
    ring
  unfold tuned exactThreshold
  push_cast
  exact two_max _ _ hx h

theorem recover_any (x : ℚ) (hx : (x:ℝ) ∈ Domain) (n : ℕ) (hn : 4*x.den^2<2^n) :
    let a := tuned x
    let q := exactThreshold x
    let r := runFast (classify a) (sparse a) q
    sign q r=.eq ∧ r.atParam=x ∧ r.window.depth ≤ n := by
  obtain ⟨hp,hu,hq⟩ := any_contact x hx
  have he := (compare_maximum (sparse (tuned x)) (exactThreshold x) hx hp).2.1.mpr hq
  obtain ⟨ht,_,_,_,hm⟩ := rational_witness _ _ he
  dsimp only
  rw [fast_result]
  exact ⟨he,Rat.cast_injective (α:=ℝ) (hu _ ht hm),denominator_cost _ _ hx hp hn⟩

noncomputable def irrationalLocation : ℝ := 2*Real.sqrt 2-2

theorem location_inside : irrationalLocation ∈ Domain := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hh := Real.sqrt_nonneg 2
  unfold irrationalLocation
  constructor <;> nlinarith only [hs,hh]

theorem location_not_rational : Irrational irrationalLocation := by
  have he := (irrational_sqrt_two.mul_ratCast (by norm_num : (2:ℚ) ≠ 0)).add_ratCast (-2)
  simpa only [Rat.cast_neg,Rat.cast_ofNat,sub_eq_add_neg,mul_comm,irrationalLocation] using he

theorem irrational_example :
    let a := two (1/2) 0
    PeakAt (objective a) irrationalLocation ∧
    (∀ t ∈ Domain, PeakAt (objective a) t → t=irrationalLocation) ∧
    objective a irrationalLocation = 3/4-Real.sqrt 2/2 ∧
    Irrational (objective a irrationalLocation) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hh : (2+irrationalLocation)^2=8 := by
    unfold irrationalLocation
    linarith only [hs]
  have hc : ((((1/2:ℚ):ℝ))^2+((0:ℚ):ℝ)^2)/2=1/(2+irrationalLocation)^2 := by
    rw [hh]
    norm_num
  obtain ⟨hp,hu,hv⟩ := two_max _ _ location_inside hc
  refine ⟨hp,hu,?_,?_⟩
  · rw [hv,hh]
    unfold irrationalLocation
    linarith only [hs]
  intro hr
  obtain ⟨q,hq⟩ := hr
  obtain ⟨t,ht,hm⟩ := has_rational_peak _ location_inside hp hq.symm
  exact location_not_rational.ne_rat t (hu _ ht hm).symm

theorem compare_irrational (q : ℚ) :
    let a := two (1/2) 0
    (decision (sparse a) q=.lt ↔ 3/4-Real.sqrt 2/2 < q) ∧
    (decision (sparse a) q=.gt ↔ (q:ℝ) < 3/4-Real.sqrt 2/2) ∧
    decision (sparse a) q ≠ .eq := by
  obtain ⟨hp,_,he,hi⟩ := irrational_example
  have hc := compare_maximum (sparse (two (1/2) 0)) q location_inside hp
  exact ⟨hc.1.trans (by rw [he]),hc.2.2.trans (by rw [he]),
    fun h => hi.ne_rat q (hc.2.1.mp h)⟩

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.any_contact
#print axioms Kasumi.PressureExact.recover_any
#print axioms Kasumi.PressureExact.location_inside
#print axioms Kasumi.PressureExact.location_not_rational
#print axioms Kasumi.PressureExact.irrational_example
#print axioms Kasumi.PressureExact.compare_irrational
