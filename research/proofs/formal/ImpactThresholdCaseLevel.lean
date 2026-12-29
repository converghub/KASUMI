import ImpactThresholdCase

/-! A single hot bit and the exact temperature at its threshold give the same heat interval.
Conversions preserve the energy and the original law near both observed states. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Thermometer
open Quadratic Filter Set
open scoped Topology

variable {h u L H a b : ℝ} {f : Plane → ℝ} {r s : Quote}

theorem mix_law (hf : BoundedLaw 1 f) (hr : Reads A f)
    (hl : Feasible (sensor 1 1 0 0 h A) L r) (hu : Feasible (sensor 1 1 0 0 h A) H s)
    (hlt : L < H) (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
    (hp : 0 < a*r.1+b*s.1) (ht : 0 < a*r.2+b*s.2) :
    ∃ G, BoundedLaw 1 G ∧ Fits f G (range (site ∘ A)) ∧
      G (pair 1 0) = a*L+b*H ∧ tval G (pair 1 0) = a*r.2+b*s.2 := by
  let x := a • r + b • s
  have hm : ∀ i, 0 < slack 1 (pair 1 0) (a*L+b*H) f (site (A i)) x := by
    intro i
    have hs := sensor_mix one_pos hlt hl hu ha hb hab i
    rw [slack_rows hr]
    exact lt_min (hs false) (hs true)
  obtain ⟨G,hG,hfit,he,hg⟩ :=
    insert_capped cone_open cone_convex one_pos (finite_range (site ∘ A)).isCompact hf
      (p := pair 1 0) (u := a*L+b*H) ((slope_mem x.1 x.2).mpr ⟨hp,ht⟩)
      (by rintro _ ⟨i,rfl⟩; exact (allows_iff _).mp ((slack_pos _ _).mp (hm i)))
  exact ⟨G,hG,hfit,he,by simp [tval,hg,slope_apply,fst,snd,x]⟩

theorem level_reach (hh : 3 ≤ h) (hf : BoundedLaw 1 f) (hr : Reads A f)
    (hu : Strict (sensor 1 1 0 0 h A) u) :
    ∃ G, BoundedLaw 1 G ∧ Fits f G (range (site ∘ A)) ∧
      G (pair 1 0) = u ∧ tval G (pair 1 0) = h := by
  obtain ⟨hd,hu⟩ := (strict_iff hh).mp hu
  have hr' := (stationary hh (Real.sq_sqrt hd.le)).feasible
  have hl := (stationary hh (x := -Real.sqrt (delta h)) (by rw [neg_sq,Real.sq_sqrt hd.le])).feasible
  rw [mul_neg,←sub_eq_add_neg] at hl
  let L := 28-3*h/2-3*Real.sqrt (delta h)
  let H := 28-3*h/2+3*Real.sqrt (delta h)
  have hlt : L < H := hu.1.trans hu.2
  have hdif := sub_pos.mpr hlt
  let a := (H-u)/(H-L)
  let b := (u-L)/(H-L)
  have ha : 0 < a := div_pos (sub_pos.mpr hu.2) hdif
  have hb : 0 < b := div_pos (sub_pos.mpr hu.1) hdif
  have hab : a+b = 1 := by unfold a b; field_simp
  have hm : a*L+b*H = u := by unfold a b; field_simp; ring
  have ht : a*h+b*h = h := by rw [←add_mul,hab,one_mul]
  have hp : 0 < a*(4 + -Real.sqrt (delta h))+b*(4+Real.sqrt (delta h)) :=
    add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sensor_axes hl).1) (mul_pos hb (by positivity))
  obtain ⟨G,hG,hg,he,ht'⟩ := mix_law hf hr hl hr' hlt ha hb hab hp
    (show 0 < a*h+b*h by linarith)
  exact ⟨G,hG,hg,he.trans hm,ht'.trans ht⟩

theorem level_enter (hf : BoundedLaw 1 f) (hr : Reads A f)
    (ht : tval f (pair 1 0) = h) : Strict (sensor 1 1 0 0 h A) (f (pair 1 0)) := by
  let P := pval f (pair 1 0)
  have hp : 0 < P := neg_pos.mpr (hf _).1.gradient.1
  let u := f (pair 1 0)
  let Z := sensor 1 1 0 0 h A
  have hm (i : Bool × Bool) : 0 < eval (Z (.inl i)) u (P,h) := by
    have hs := allows_of_fit one_pos hf (fun _ _ => EventuallyEq.rfl) hidden _ ⟨i.1,rfl⟩
    rw [ht] at hs
    have he : 0 < slack 1 (pair 1 0) u f (site (A i.1)) (P,h) := (slack_pos _ _).mpr hs
    rw [slack_rows hr,lt_min_iff] at he
    rcases i with ⟨i,_|_⟩
    · exact he.1
    exact he.2
  have he (i : Bool × Bool) : ∀ᶠ T in 𝓝 h, 0 < eval (Z (.inl i)) u (P,T) := by
    have hc : Continuous (fun T => eval (Z (.inl i)) u (P,T)) := by
      simp only [eval,normSq]
      fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (hm i))
  have ht' : ∀ᶠ T in 𝓝[>] h, h < T := self_mem_nhdsWithin
  obtain ⟨T,hT,hx⟩ := (ht'.and ((eventually_all.mpr he).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨(P,T),?_⟩
  rintro (i|(_|_))
  · exact hx i
  · simpa [sensor,threshold,eval] using hp
  simpa [sensor,threshold,eval,neg_add_eq_sub] using sub_pos.mpr hT

theorem level_to_hot (hh : 3 ≤ h) (hf : BoundedLaw 1 f) (hr : Reads A f)
    (ht : tval f (pair 1 0) = h) :
    ∃ G, models h G ∧ Fits f G (range (site ∘ A)) ∧ G (pair 1 0) = f (pair 1 0) := by
  obtain ⟨G,hG,hg,he⟩ := sensor_reach one_pos le_rfl (by linarith) hf hr (level_enter hf hr ht)
  exact ⟨G,⟨hG.1,reads_fits hr hg,hG.2.2⟩,hg,he⟩

theorem hot_to_level (hh : 3 ≤ h) (hf : models h f) :
    ∃ G, BoundedLaw 1 G ∧ Fits f G (range (site ∘ A)) ∧
      G (pair 1 0) = f (pair 1 0) ∧ tval G (pair 1 0) = h :=
  level_reach hh hf.1 hf.2.1 ((models_iff (by linarith)).mp ⟨f,hf,rfl⟩)

theorem level_heat (hh : 3 ≤ h) (q : ℝ) :
    (∃ F, BoundedLaw 1 F ∧ Reads A F ∧ tval F (pair 1 0) = h ∧
      dissipation A false true F = q) ↔ ∃ F, models h F ∧ dissipation A false true F = q := by
  constructor
  · rintro ⟨F,hf,hr,ht,rfl⟩
    obtain ⟨G,hG,_,he⟩ := level_to_hot hh hf hr ht
    exact ⟨G,hG,by rw [heat_eq hG.2.1,he,heat_eq hr]⟩
  rintro ⟨F,hf,rfl⟩
  obtain ⟨G,hG,hg,he,ht⟩ := hot_to_level hh hf
  have hr := reads_fits hf.2.1 hg
  exact ⟨G,hG,hr,ht,by rw [heat_eq hr,he,heat_eq hf.2.1]⟩

end Kasumi.Impact.Envelope.Thermometer
#print axioms Kasumi.Impact.Envelope.Thermometer.mix_law
#print axioms Kasumi.Impact.Envelope.Thermometer.level_reach
#print axioms Kasumi.Impact.Envelope.Thermometer.level_enter
#print axioms Kasumi.Impact.Envelope.Thermometer.level_to_hot
#print axioms Kasumi.Impact.Envelope.Thermometer.hot_to_level
#print axioms Kasumi.Impact.Envelope.Thermometer.level_heat
