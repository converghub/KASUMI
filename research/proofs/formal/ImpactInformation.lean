import ImpactObservable

/-! Characterize exactly which scalar targets are recoverable from
the complete temperature-erased experiment and optional further shots.
The target may be signed and may be constant. -/
noncomputable section
namespace Kasumi.Impact.Inference
open Coupled Film Shot

variable {o : Shot} {B : Bench o} {a b : Fluid}
  (d : Setup) (E : Study B) {I : Type} (p : I → o.Probe)

abbrev Target (o : Shot) := ∀ a, Fits o a → ℝ

def Direction (F : Target o) (q : ℝ) :=
  ∀ a b, ∀ ha : Fits o a, ∀ hb : Fits o b, F b hb - F a ha = q * (b.heat o.d - a.heat o.d)

def Resolved (F : Target o) (e : ℝ) :=
  ∃ D : Capture → Policy I, ∀ a, ∀ ha : Fits o a, ∀ y,
    Outputs p a y (D (record d (E.run ha))) → |y - F a ha| ≤ e

variable {F : Target o} {q e : ℝ} (h : Direction F q)

include h in
theorem affine : ∃ c, ∀ a, ∀ ha : Fits o a, F a ha = c + q * a.heat o.d := by
  obtain ⟨g,hg⟩ := o.exists_exponent
  have hx := Shot.fits hg
  refine ⟨F _ hx - q * (o.material g hg).heat o.d,fun a ha => ?_⟩
  linarith only [h _ _ hx ha]

theorem normalize : Resolved d E p F e ↔
    ∃ D : Policy I, ∀ a, ∀ ha : Fits o a, ∀ y, Outputs p a y D → |y-F a ha| ≤ e := by
  constructor
  · rintro ⟨D,hD⟩
    obtain ⟨g,hg⟩ := o.exists_exponent
    refine ⟨D (record d (E.run (Shot.fits hg))),fun a ha y hy => ?_⟩
    rw [same_capture d E (Shot.fits hg) ha] at hy
    exact hD a ha y hy
  rintro ⟨D,hD⟩
  exact ⟨fun _ => D,hD⟩

include h in
theorem fixed_target (hz : q = 0) : Resolved d E p F e ↔ 0 ≤ e := by
  obtain ⟨c,hc⟩ := affine h
  subst q
  simp only [zero_mul,add_zero] at hc
  rw [normalize]
  constructor
  · rintro ⟨D,hD⟩
    obtain ⟨g,hg⟩ := o.exists_exponent
    obtain ⟨y,hy⟩ := terminates p D (o.material g hg)
    exact (abs_nonneg _).trans (hD _ (Shot.fits hg) y hy)
  refine fun he => ⟨.report c,fun a ha y hy => ?_⟩
  change y = c at hy
  rw [hy,hc,sub_self,abs_zero]
  exact he

include h in
theorem transform (hn : q ≠ 0) : Resolved d E p F e ↔
    ∃ D, Guarantees p D (e/|q|) := by
  obtain ⟨c,hc⟩ := affine h
  rw [normalize]
  constructor
  · rintro ⟨D,hD⟩
    refine ⟨adjust (fun y => (y-c)/q) D,fun a ha u hu => ?_⟩
    obtain ⟨y,hy,rfl⟩ := (adjustment _ _ _ _ _).mp hu
    have m := hD a ha y hy
    rw [hc] at m
    rw [show (y-c)/q-a.heat o.d = (y-(c+q*a.heat o.d))/q by
      field_simp; ring,abs_div]
    exact div_le_div_of_nonneg_right m (abs_nonneg _)
  rintro ⟨D,hD⟩
  refine ⟨adjust (fun y => c+q*y) D,fun a ha u hu => ?_⟩
  obtain ⟨y,hy,rfl⟩ := (adjustment _ _ _ _ _).mp hu
  rw [hc,add_sub_add_left_eq_sub,←mul_sub,abs_mul,mul_comm]
  exact (le_div_iff₀ (abs_pos.mpr hn)).mp (hD a ha y hy)

include h in
theorem price : Resolved d E p F e ↔
    |q| * o.radius ≤ e ∨ ∃ i, |q| * o.risk (p i) ≤ e := by
  by_cases hz : q = 0
  · rw [fixed_target d E p h hz]
    simp only [hz,abs_zero,zero_mul]
    exact ⟨Or.inl,fun e => e.elim id (fun a => a.choose_spec)⟩
  rw [transform d E p h hz,Shot.attainable]
  simp only [le_div_iff₀ (abs_pos.mpr hz),mul_comm _ |q|]

theorem measured (m : Meter E) :
    Direction (o := o) (fun _ h => value d E h m) (coefficient E m) :=
  fun _ _ ha hb => rank_one d E ha hb m

theorem collection {K : Type} [Fintype K] (m : K → Meter E) :
    Direction (o := o) (fun _ h => ∑ i, value d E h (m i)) (∑ i, coefficient E (m i)) := by
  intro a b ha hb
  rw [←Finset.sum_sub_distrib,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => rank_one d E ha hb (m i))

end Kasumi.Impact.Inference
#print axioms Kasumi.Impact.Inference.affine
#print axioms Kasumi.Impact.Inference.normalize
#print axioms Kasumi.Impact.Inference.fixed_target
#print axioms Kasumi.Impact.Inference.transform
#print axioms Kasumi.Impact.Inference.price
#print axioms Kasumi.Impact.Inference.measured
#print axioms Kasumi.Impact.Inference.collection
