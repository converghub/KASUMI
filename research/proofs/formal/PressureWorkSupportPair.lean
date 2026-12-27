import PressureWorkSupports

/-! Completeness of the one-line or opposite-slope pair test for every finite family of affine majorants. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical

variable {I : Type*} {s : Finset I} {a m : Vec I} {T : ℝ}

theorem two_suffice :
    cutsCover s a m T ↔ fromOne s a m T ∨ fromPair s a m T := by
  refine ⟨fun hit => ?_,fun h => h.elim single_cover pair_cover⟩
  by_cases h : fromOne s a m T
  · exact Or.inl h
  right
  obtain ⟨p,hp,h₀⟩ := hit 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨q,hq,h₁⟩ := hit 1 ⟨zero_le_one,le_rfl⟩
  have hp' : 0 < m p := by
    by_contra! hn
    exact h ⟨p,hp,max_le (by linarith) (by linarith)⟩
  have hq' : m q < 0 := by
    by_contra! hn
    exact h ⟨q,hq,max_le (by linarith) (by linarith)⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image (s.filter (fun j => 0 < m j)) (crossing a m T)
    ⟨p,mem_filter.mpr ⟨hp,hp'⟩⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image (s.filter (fun j => m j < 0)) (crossing a m T)
    ⟨q,mem_filter.mpr ⟨hq,hq'⟩⟩
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  refine ⟨i,hi,j,hj,hi',hj',pair_at_crossing a m T hi' hj' ?_⟩
  have hl := ((hits_right a m T hp' 0).mp h₀).trans (hmax _ (mem_filter.mpr ⟨hp,hp'⟩))
  have hr := (hmin _ (mem_filter.mpr ⟨hq,hq'⟩)).trans ((hits_left a m T hq' 1).mp h₁)
  by_contra! hg
  obtain ⟨y,hy,hy'⟩ := exists_between hg
  obtain ⟨k,hk,he⟩ := hit y ⟨hl.trans hy.le,hy'.le.trans hr⟩
  rcases lt_trichotomy (m k) 0 with hn|hz|hp
  · exact (not_le.mpr hy') ((hmin _ (mem_filter.mpr ⟨hk,hn⟩)).trans
      ((hits_left a m T hn _).mp he))
  · rw [hz,zero_mul,add_zero] at he
    exact h ⟨k,hk,by simpa [singleCap,hz]⟩
  exact (not_le.mpr hy) (((hits_right a m T hp _).mp he).trans
    (hmax _ (mem_filter.mpr ⟨hk,hp⟩)))

theorem support_limit {F : ℝ → ℝ} (hs : ∀ i ∈ s, ∀ y ∈ Domain, F y ≤ a i + m i*y)
    (hc : fromOne s a m T ∨ fromPair s a m T) : ∀ y ∈ Domain, F y ≤ T := by
  intro y hy
  obtain ⟨i,hi,hv⟩ := two_suffice.mpr hc y hy
  exact (hs i hi y hy).trans hv

theorem sample_limit {F : ℝ → ℝ} {o : ℝ → Cut} {r : I → ℝ} (he : Envelope F o)
    (hr : ∀ i ∈ s, r i ∈ Domain) :
    let c := fun i => (o (r i)).height - (r i)*(o (r i)).rate
    let d := fun i => (o (r i)).rate
    fromOne s c d T ∨ fromPair s c d T → ∀ y ∈ Domain, F y ≤ T := by
  refine support_limit (fun i hi y hy => ?_)
  exact (he.upper _ (hr i hi) y hy).trans_eq (by rw [line]; ring)

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.two_suffice
#print axioms Kasumi.PressureWork.support_limit
#print axioms Kasumi.PressureWork.sample_limit
