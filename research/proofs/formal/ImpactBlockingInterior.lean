import ImpactBlockingField

/-! Construct a strictly feasible input-field point by moving off the (possibly
price-constrained) peak along one explicit chord and taking the central energy. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {K : Subfield ℝ}

theorem costs_in (h : Input K t τ σ p q A) (hr : quoteOver K r) (i : ι) :
    low t τ σ A r i ∈ K ∧ high t τ σ A r i ∈ K :=
  ⟨(coef_over (rows_in h (.inl (i,false))) hr hr).2.2,
    (coef_over (rows_in h (.inl (i,true))) hr hr).2.2⟩

theorem blend_in {x : ℝ} (hv : v ∈ K) (hu : u ∈ K) (hx : x ∈ K)
    (hs : quoteOver K s) (hr : quoteOver K r) : quoteOver K (blend v u x s r) := by
  have ha := K.div_mem (K.sub_mem hu hx) (K.sub_mem hu hv)
  have hb := K.div_mem (K.sub_mem hx hv) (K.sub_mem hu hv)
  exact ⟨K.add_mem (K.mul_mem ha hs.1) (K.mul_mem hb hr.1),
    K.add_mem (K.mul_mem ha hs.2) (K.mul_mem hb hr.2)⟩

variable [Finite ι] [Nonempty ι]

theorem baseline_over (hk : Input K t τ σ p q A) :
    ∃ v s, v < 0 ∧ v ∈ K ∧ quoteOver K s ∧ ∀ i, 0 < eval (width t τ σ p q A i) v s := by
  let z : Quote := (p+1,q+1)
  have hz : quoteOver K z := ⟨K.add_mem hk.pressure K.one_mem,
    K.add_mem hk.temperature K.one_mem⟩
  obtain ⟨i,j,h⟩ := minima t τ σ A z
  let x := low t τ σ A z i + high t τ σ A z j
  have hx : x ∈ K := K.add_mem (costs_in hk hz i).1 (costs_in hk hz j).2
  have hm : min x 0 ∈ K := by
    rcases min_choice x 0 with h'|h' <;> rw [h']
    · exact hx
    exact K.zero_mem
  refine ⟨min x 0-1,z,by linarith [min_le_right x 0],K.sub_mem hm K.one_mem,hz,
    (open_width h).mpr ⟨?_,?_,?_⟩⟩
  · change p < p + 1; linarith
  · change q < q + 1; linarith
  change min x 0-1 < x
  linarith [min_le_left x 0]

theorem moved_width (hk : Input K t τ σ p q A) (ht : 0 < t)
    (h : Feasible (width t τ σ p q A) u r) (hu : 0 < u) (hu' : u ∈ K) (hr : quoteOver K r) :
    ∃ s, quoteOver K s ∧ ∀ i, 0 < eval (width t τ σ p q A i) (u/2) s := by
  obtain ⟨v,s,hv,hv',hs,h1⟩ := baseline_over hk
  exact ⟨_,blend_in hv' hu' (K.div_mem hu' (two_mem K)) hs hr,
    blend_prices ht (by linarith) (by linarith) h1 h⟩

theorem interior_over (hk : Input K t τ σ p q A) (ht : 0 < t)
    (he : ∃ v, Strict (sensor t τ σ p q A) v) :
    ∃ x s, x ∈ K ∧ quoteOver K s ∧ ∀ i, 0 < eval (sensor t τ σ p q A i) x s := by
  obtain ⟨u,r,w,h,hu',hr,_⟩ := peak_over hk ht
  have hu := (decision ht h).mp he
  obtain ⟨s,hs,h1⟩ := moved_width hk ht h.feasible hu hu' hr
  obtain ⟨i,j,hm⟩ := minima t τ σ A s
  obtain ⟨hp,hq,ha⟩ := (open_width hm).mp h1
  exact ⟨(high t τ σ A s j-low t τ σ A s i)/2,s,K.div_mem
    (K.sub_mem (costs_in hk hs j).2 (costs_in hk hs i).1) (two_mem K),hs,
    (open_sensor hm).mpr ⟨hp,hq,by linarith,by linarith⟩⟩

theorem two_sided (hk : Input K t τ σ p q A) (ht : 0 < t) :
    (∃ x s, x ∈ K ∧ quoteOver K s ∧ ∀ i, 0 < eval (sensor t τ σ p q A i) x s) ↔
    ¬ ∃ w, Refutes (width t τ σ p q A) w ∧ 0 < total (width t τ σ p q A) w ∧
      weightOver K w := by
  rw [← obstruction_over hk ht,not_not]
  exact ⟨fun ⟨x,s,_,_,h⟩ => ⟨x,s,h⟩,interior_over hk ht⟩

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.costs_in
#print axioms Kasumi.Impact.Envelope.Blocking.blend_in
#print axioms Kasumi.Impact.Envelope.Blocking.baseline_over
#print axioms Kasumi.Impact.Envelope.Blocking.moved_width
#print axioms Kasumi.Impact.Envelope.Blocking.interior_over
#print axioms Kasumi.Impact.Envelope.Blocking.two_sided
