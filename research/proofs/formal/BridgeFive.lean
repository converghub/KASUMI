import BridgeBook

/-! The continuum choice changes the allocation between physical heating
and spatial error even for a single fixed finite-volume trial. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock Set CompareFV FaceHeat FiveTerms

variable {N : ℝ} (hN : 1 < N) (V : ℝ) {a b c t : ℝ}
  {C F : Type*} [Fintype C] [Fintype F] {S : Scheme C F D D}
  {q : ℝ → State C D D} {τ : ℕ → ℝ} {v z : ℕ → State C D D} {n : ℕ}

theorem five (ha : 0 < a) (hb : 0 < b) (hc : c ≤ 1)
    (ht : t ∈ Icc 0 (duration (scale hN))) (yz : Plane)
    (trial : Trial material S q τ v z n 0 t) :
    let d := ledger hN V a b c t yz
    let e := parts S q τ v z n 0 t d
    internal (z n) - internal (q 0) + d.outflow - d.reversible =
      e.shock + e.friction + e.space + e.time + e.iteration ∧
    0 ≤ e.shock ∧ 0 ≤ e.friction ∧
    e.space = internal (q t) - internal (q 0) - d.change ∧
    e.time = internal (v n) - internal (q t) ∧
    e.iteration = internal (z n) - internal (v n) ∧
    (e.iteration = defect S τ z n ↔ drift S τ v z n = 0) := by
  have h := FiveTerms.compare (balanced hN V ha hb hc ht yz) ht.1 trial
  refine ⟨?_,h.2⟩
  rw [← trial.initial.2]
  exact h.1

theorem bulk_channels (ha : 0 < a) (hb : 0 < b) (hc : c ≤ 1)
    (ht : t ∈ Icc 0 (duration (scale hN))) (yz : Plane)
    (trial : Trial material S q τ v z n 0 t) :
    let e := parts S q τ v z n 0 t (ledger hN V a b c t yz)
    e.shock = t * front hN V FrontHeat.shock 0 0 ∧
    e.friction = (a+b)*amount c t ∧
    e.space = internal (q t) - internal (q 0) - (a+b)*amount c t := by
  have eq := (balanced hN V ha hb hc ht yz).1
  rw [Kasumi.Slab.Book.net,(rates hN V ha hb c t yz).1] at eq
  have he : (ledger hN V a b c t yz).change = (a+b)*amount c t := by
    refine Eq.trans ?_ (bulk_eq hN V a b hc ht yz)
    change _ = (ledger hN V a b c t yz).drag
    linarith only [eq]
  exact ⟨(rates hN V ha hb c t yz).2,bulk_eq hN V a b hc ht yz,
    (five hN V ha hb hc ht yz trial).2.2.2.1.trans (by rw [he])⟩

theorem reallocate (x y : Split) (u v w : ℝ)
    (hs : x.shock = y.shock) (ht : x.time = y.time) (hi : x.iteration = y.iteration)
    (ha : x.friction = u) (hb : y.friction = v)
    (hc : x.space = w-u) (hd : y.space = w-v) (he : u < v) :
    x.sum = y.sum ∧ x.shock = y.shock ∧ x.time = y.time ∧ x.iteration = y.iteration ∧
    x.friction < y.friction ∧ y.space < x.space ∧
    x.space - y.space = y.friction - x.friction := by
  rw [Split.sum,Split.sum,hs,ht,hi,ha,hb,hc,hd]
  refine ⟨?_,rfl,rfl,rfl,he,sub_lt_sub_left he _,?_⟩ <;> ring

theorem ambiguity (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hu : t ≤ duration (scale hN)) (yz : Plane) (trial : Trial material S q τ v z n 0 t) :
    let E := fun c => parts S q τ v z n 0 t (ledger hN V a b c t yz)
    (E 0).sum = (E 1).sum ∧ (E 0).shock = (E 1).shock ∧
    (E 0).time = (E 1).time ∧ (E 0).iteration = (E 1).iteration ∧
    (E 0).friction < (E 1).friction ∧ (E 1).space < (E 0).space ∧
    (E 0).space - (E 1).space = (E 1).friction - (E 0).friction := by
  intro E
  have hw : t ∈ Icc 0 (duration (scale hN)) := ⟨ht.le,hu⟩
  obtain ⟨s,f,p⟩ := bulk_channels hN V ha hb zero_le_one hw yz trial
  obtain ⟨u,g,r⟩ := bulk_channels hN V ha hb (c:=1) le_rfl hw yz trial
  have he : amount 0 t < amount 1 t := by
    have h := heat_gap t ht
    unfold accumulated at h
    unfold amount
    linarith only [h]
  have h := mul_lt_mul_of_pos_left he (add_pos ha hb)
  have h₁ : (E 0).time = (E 1).time := by simp only [E,parts]
  have h₂ : (E 0).iteration = (E 1).iteration := by simp only [E,parts]
  exact reallocate (E 0) (E 1) _ _ _ (s.trans u.symm) h₁ h₂ f g p r h

theorem error_bound (ha : 0 < a) (hb : 0 < b) (hc : c ≤ 1)
    (ht : t ∈ Icc 0 (duration (scale hN))) (yz : Plane) (trial : Trial material S q τ v z n 0 t)
    (x : X) {y ε : ℝ} (hy : |y-sensor (joined hN V c t x)| ≤ ε) :
    let e := parts S q τ v z n 0 t (ledger hN V a b c t yz)
    let estimate := (a+b)*predict t ε y
    |e.friction - estimate| ≤ (a+b)*risk t ε ∧
    |e.space - (internal (q t) - internal (q 0) - estimate)| ≤ (a+b)*risk t ε := by
  rw [sensor_eq] at hy
  obtain ⟨_,f,p⟩ := bulk_channels hN V ha hb hc ht yz trial
  have h := mul_le_mul_of_nonneg_left (certificate hc ht.1 hy) (add_pos ha hb).le
  dsimp only
  rw [f,p,sub_sub_sub_cancel_left,abs_sub_comm ((a+b)*predict t ε y),← mul_sub,
    abs_mul,abs_of_pos (add_pos ha hb)]
  exact ⟨h,h⟩

end Kasumi.Bridge
#print axioms Kasumi.Bridge.five
#print axioms Kasumi.Bridge.bulk_channels
#print axioms Kasumi.Bridge.reallocate
#print axioms Kasumi.Bridge.ambiguity
#print axioms Kasumi.Bridge.error_bound
