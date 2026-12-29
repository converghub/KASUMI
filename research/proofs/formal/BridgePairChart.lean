import BridgeChart
import BridgeExchange

/-! The two condensed phases are spatially uniform. Their moving-frame
fluxes have only a temporal contribution to the divergence. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock
attribute [local simp] last3

variable {s : Stream} {V A c t : ℝ} {i : D}

theorem pair_state (hi : i ≠ 0) (s : Stream) (V A c t : ℝ) (x : X) :
    layer s V A (slip c) t x i = member (material i) (side i) A (slip c) t x := by
  fin_cases i
  · exact False.elim (hi rfl)
  all_goals
    norm_num [side,Fin.ext_iff,layer,cell,material,member,thermalPair,hot,cold,
      Matrix.cons_val,sub_eq_add_neg]

theorem pair_positive (hi : i ≠ 0) (h : Bracket s.T A (d t) (slip c t)) :
    0 < thermalPair (side i) A (d t) (slip c t) := by
  fin_cases i
  · exact False.elim (hi rfl)
  · simpa [thermalPair,side,Fin.ext_iff,hot] using (h.positive.trans h.bottom).trans h.top
  simpa [thermalPair,side,Fin.ext_iff,cold,sub_eq_add_neg] using h.positive

theorem pair_flat (hi : i ≠ 0) (s : Stream) (V A c t : ℝ) (x y : X) (b : Slot)
    (m : Component) :
    current material i b (layer s V A (slip c) t x) m =
      current material i b (layer s V A (slip c) t y) m := by
  cases m <;> simp only [current,pair_state hi,member]

theorem pair_time (hi : i ≠ 0) (h : Bracket s.T A (d t) (slip c t))
    (V : ℝ) (x : X) (m : Component) :
    HasDerivAt (fun v => current material i none (layer s V A (slip c) v x) m)
      (change material i none (layer s V A (slip c) t x)
        (pairJet (material i) (side i) A (d t) (slip c t) none) m) t := by
  have a := member_solves (material i) (side i) A c t x (side_sq i) (pair_positive hi h)
  cases m <;> simp only [current,change,temp,pair_state hi]
  · exact (a.along none).mass_eq
  · exact (a.along none).mom_eq _
  · exact (a.along none).energy_eq
  exact ContinuumEntropy.current_deriv (a.along none) (a.reg none).1 (a.reg none).2

theorem pair_change (hi : i ≠ 0) (h : Bracket s.T A (d t) (slip c t))
    (V : ℝ) (x : X) (m : Component) :
    let q := layer s V A (slip c) t x
    let r := pairJet (material i) (side i) A (d t) (slip c t) none
    change material i none q r m = rhs A i m q := by
  intro q r
  obtain ⟨_,_,_,hj,hf,hw⟩ := exchange h V t x
  obtain ⟨hu,hv⟩ := sources hf hj hw
  have hm : r.dm = 0 := rfl
  have hp (a : D) : r.dp a = applied A q i a := by
    unfold q layer
    rw [hu]
    fin_cases i
    · exact False.elim (hi rfl)
    all_goals
      norm_num [r,pairJet,temporalRate,side,transfer,massOf,Fin.ext_iff,Matrix.cons_val]
  have he : r.dE = power A q i := by
    unfold q layer
    rw [hv]
    fin_cases i
    · exact False.elim (hi rfl)
    all_goals
      norm_num [r,pairJet,temporalRate,side,massOf,Fin.ext_iff,Matrix.cons_val]
      ring
  cases m with
  | mass => exact hm
  | momentum a => exact hp a
  | energy => exact he
  | entropy =>
    simp only [change,rhs,value,ContinuumEntropy.production,hm,he,power,PhaseAffine.dot,
      hp,applied,mul_neg,Finset.sum_neg_distrib,theta,mul_zero,zero_add,add_zero,sub_zero,
      sub_add_cancel,sub_neg_eq_add]

theorem pair_regular (hi : i ≠ 0) (h : Bracket s.T A (d t) (slip c t)) (V : ℝ) (x : X) :
    RegularAt (fun e => layer s V A (slip c) e.1 e.2) (t,x) i := by
  have hp := (keep_rate (pair_rate (side i) A c t) (pair_positive hi h)).continuousAt
  have hw := (slip_rate c t).continuousAt
  have ht : ContinuousAt (fun y : Event => y.1) (t,x) := continuousAt_fst
  constructor <;> simp only [pair_state hi,member,state]
  · exact continuousAt_const
  · exact (hp.comp ht).const_mul (((material i).γ-1)*massOf 0)
  intro a
  exact ((hw.comp ht).const_mul (side i)).const_mul (tangent a)

theorem pair_regular_rate (i : D) (A c : ℝ) (e : Event) :
    RegularRate (fun y => pairJet (material i) (side i) A (d y.1) (slip c y.1) none) e := by
  have hw : ContinuousAt (fun y : Event => slip c y.1) e :=
    (slip_rate c _).continuousAt.comp continuousAt_fst
  have hd : ContinuousAt (fun y : Event => d y.1) e :=
    (d_rate _).continuousAt.comp continuousAt_fst
  have hg := gain_cont.continuousAt.comp (hd.prodMk_nhds hw)
  have hv := (hg.neg.mul hw).const_mul (side i)
  have du := (hg.mul (hw.pow 2)).sub ((hd.const_mul A).const_mul (side i))
  exact ⟨continuousAt_const,fun a => (hv.const_mul (tangent a)).const_mul (massOf 0),
    (du.add ((hw.const_mul (side i)).mul hv)).const_mul (massOf 0),
    fun a => hv.const_mul (tangent a)⟩

theorem pair_chart (s : Stream) (V A c : ℝ) (i : D) (hi : i ≠ 0) (m : Component) :
    ∃ R : Vector, ∀ p : Point, Bracket s.T A (d p.1.1) (slip c p.1.1) →
      Column (transport V i m (layer s V A (slip c))) R p ∧
      (∑ b, R b p) = rhs A i m (layer s V A (slip c) p.1.1 (point V p)) := by
  let R : Vector := fun b p => if b = none then
    change material i none (layer s V A (slip c) p.1.1 (point V p))
      (pairJet (material i) (side i) A (d p.1.1) (slip c p.1.1) none) m else 0
  refine ⟨R,fun p h => ?_⟩
  have hu := pair_regular hi h V (point V p)
  have hx : ContinuousAt (fun y : Point => point V y) p := by
    apply continuousAt_pi.mpr
    intro a
    fin_cases a
    · change ContinuousAt (fun y : Point => y.1.2 + V*y.1.1) p
      fun_prop
    · exact continuousAt_fst.comp continuousAt_snd
    exact continuousAt_snd.comp continuousAt_snd
  have ht : ContinuousAt (fun y : Point => y.1.1) p :=
    continuousAt_fst.comp continuousAt_fst
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro b
    have hf (j : Slot) := (current_cont hu material j m).comp₂_of_eq ht hx rfl
    exact (hf b).sub ((hf none).const_mul (if b = timeX then V else 0))
  · rintro (_|a)
    · have hr := pair_regular_rate i A c (p.1.1,point V p)
      have hd := (change_cont hu hr material none m).comp₂_of_eq ht hx rfl
      simp only [R,if_true]
      exact hd
    exact continuousAt_const
  · rintro (_|a)
    · simp only [R,transport,vary,place,timeX,reduceCtorEq,if_false,zero_mul,sub_zero,if_true]
      convert pair_time hi h V (point V p) m using 1
      funext v
      exact pair_flat hi s V A c v _ _ none m
    have flat : (fun v => transport V i m (layer s V A (slip c)) (some a)
        (vary p (some a) v)) =
        fun _ => transport V i m (layer s V A (slip c)) (some a) p := by
      funext v
      have ht : (vary p (some a) v).1.1 = p.1.1 := by fin_cases a <;> rfl
      simp only [transport,ht]
      rw [pair_flat hi s V A c p.1.1 (point V (vary p (some a) v)) (point V p) (some a) m,
        pair_flat hi s V A c p.1.1 (point V (vary p (some a) v)) (point V p) none m]
    rw [flat]
    exact hasDerivAt_const _ _
  simpa [R,Fintype.sum_option] using pair_change hi h V (point V p) m

end Kasumi.Bridge
#print axioms Kasumi.Bridge.pair_state
#print axioms Kasumi.Bridge.pair_positive
#print axioms Kasumi.Bridge.pair_flat
#print axioms Kasumi.Bridge.pair_time
#print axioms Kasumi.Bridge.pair_change
#print axioms Kasumi.Bridge.pair_regular
#print axioms Kasumi.Bridge.pair_regular_rate
#print axioms Kasumi.Bridge.pair_chart
