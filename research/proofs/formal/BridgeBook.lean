import BridgeLedger

/-! The bulk heating and each interfacial term are integrated independently.
The normal outflow is evaluated on the outer boundaries. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock Set

variable {N : ℝ} (hN : 1 < N) (V : ℝ) {a b c t : ℝ}

theorem value (ha : 0 < a) (hb : 0 < b) (hc : c ≤ 1)
    (ht : t ∈ Icc 0 (duration (scale hN))) (yz : Plane) :
    storage V a b yz (joined hN V c) t =
      a*((up N hN).P + 2*scale hN + 7/10 + amount c t) +
      b*((down N hN).P + 2*scale hN + 7/10 + amount c t) := by
  obtain ⟨hu,hd⟩ := both hN hc ht.1 ht.2
  unfold storage
  congr 1
  · refine (intervalIntegral.integral_congr (g := fun _ =>
        (up N hN).P + 2*scale hN + 7/10 + amount c t) ?_).trans ?_
    · rw [uIcc_of_le (neg_nonpos.mpr ha.le)]
      intro ξ hξ
      have he : location V t ξ yz 0 ≤ V*t := by simp [location,point,hξ.2]
      simp only [joined,if_pos he,left,layer,store_cell hu,amount]
    rw [intervalIntegral.integral_const,zero_sub,neg_neg,smul_eq_mul]
  refine (intervalIntegral.integral_congr_ae (g := fun _ =>
      (down N hN).P + 2*scale hN + 7/10 + amount c t) ?_).trans ?_
  · rw [uIoc_of_le hb.le]
    refine Filter.Eventually.of_forall ?_
    intro ξ hξ
    have he : ¬ location V t ξ yz 0 ≤ V*t := by simp [location,point,hξ.1]
    simp only [joined,if_neg he,right,layer,store_cell hd,amount]
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem bulk_eq (a b : ℝ) (hc : c ≤ 1) (ht : t ∈ Icc 0 (duration (scale hN))) (yz : Plane) :
    bulk V (scale hN) a b yz (joined hN V c) t = (a+b)*amount c t := by
  rw [← measured hN V hc ht 0,cumulative,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro s hs
  have e (x : X) := (active hN V hc ⟨hs.1,hs.2.trans ht.2⟩ x).2.2.1
  simp only [e,intervalIntegral.integral_const,smul_eq_mul]
  ring

def ledger (a b c t : ℝ) (yz : Plane) : Kasumi.Slab.Book :=
  let u := joined hN V c
  ⟨storage V a b yz u 0,storage V a b yz u t,
    ∫ s in (0:ℝ)..t, out V a b yz u s,
    ∫ s in (0:ℝ)..t, front hN V FrontHeat.rev s yz,
    ∫ s in (0:ℝ)..t, front hN V FrontHeat.shock s yz,
    bulk V (scale hN) a b yz u t⟩

theorem rates (ha : 0 < a) (hb : 0 < b) (c t : ℝ) (yz : Plane) :
    let d := ledger hN V a b c t yz
    d.outflow = d.reversible + d.shock ∧
    d.shock = t * front hN V FrontHeat.shock 0 0 := by
  have ef (s : ℝ) := (constant_front hN V s yz).1
  have eg (s : ℝ) := (constant_front hN V s yz).2
  simp only [ledger,through hN V ha hb,ef,eg,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,mul_add,and_self]

theorem balanced (ha : 0 < a) (hb : 0 < b) (hc : c ≤ 1)
    (ht : t ∈ Icc 0 (duration (scale hN))) (yz : Plane) :
    (ledger hN V a b c t yz).closes := by
  have hz : (0:ℝ) ∈ Icc 0 (duration (scale hN)) := ⟨le_rfl,ht.1.trans ht.2⟩
  have he : (ledger hN V a b c t yz).change = (ledger hN V a b c t yz).drag := by
    simp only [Kasumi.Slab.Book.change,ledger,value hN V ha hb hc ht,
      value hN V ha hb hc hz,bulk_eq hN V a b hc ht,amount,slip_zero c hc]
    ring
  obtain ⟨ho,hs⟩ := rates hN V ha hb c t yz
  refine ⟨?_,?_,?_⟩
  · rw [Kasumi.Slab.Book.net,he,ho]
    ring
  · rw [hs]
    exact mul_nonneg ht.1 (jump hN V 0 (location V 0 0 0) (by simp [location,point])).2.1.le
  change 0 ≤ bulk _ _ _ _ _ _ _
  rw [bulk_eq hN V a b hc ht,amount]
  have hw := (slip_le c t).trans (d_le t ht.1)
  exact mul_nonneg (add_pos ha hb).le
    (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (slip_pos c t).le hw 2))

end Kasumi.Bridge
#print axioms Kasumi.Bridge.value
#print axioms Kasumi.Bridge.bulk_eq
#print axioms Kasumi.Bridge.rates
#print axioms Kasumi.Bridge.balanced
