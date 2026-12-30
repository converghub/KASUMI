import ImpactTwinSample

/-! Every selected state in the released gas lies on the same
one-parameter response curve as the terminal contact state. Interior
fan rays have pressures strictly between the two endpoint pressures. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Wedge Film Set

theorem subrelease (A : Fluid) (u : ℝ) {q s : ℝ}
    (hq : -A.P < q) (hn : q < 0) (hl : Fan.head A u < s) (hr : s ≤ Fan.tail A u q) :
    ∃ y ∈ Ico q 0, Fan.tail A u y = s ∧ Fan.P A u s = A.P + y ∧
      Fan.v A u s = u - A.curve y := by
  have hz : Fan.tail A u 0 = Fan.head A u := by
    simp [Fan.tail,Fan.head,Fan.uStar,Fan.cStar,Fan.tau]
  have hc : ContinuousOn (Fan.tail A u) (Icc q 0) := by
    intro y hy
    have hp : ContinuousAt (fun r => Fan.tau A r ^ Fan.alpha A) y :=
      ((continuousAt_const.add (continuousAt_id.div_const A.P)).rpow
        continuousAt_const (.inl (Fan.tau_pos A (hq.trans_le hy.1)).ne'))
    exact ((continuousAt_const.sub (continuousAt_const.mul (hp.sub continuousAt_const))).sub
      (continuousAt_const.mul hp)).continuousWithinAt
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hn.le hc
    (show s ∈ Icc (Fan.tail A u 0) (Fan.tail A u q) from ⟨hz.trans_le hl.le,hr⟩)
  have hm := Fan.tail_values A u (hq.trans_le hy.1)
  have hv := hm.1
  rw [he] at hv
  refine ⟨y,⟨hy.1,lt_of_le_of_ne hy.2 (fun e => hl.ne (hz.symm.trans (e ▸ he)))⟩,he,?_,?_⟩
  · rw [←he]
    exact hm.2.2
  rw [hv,A.curve_expand hy.2]
  rfl

variable {S : Stack} {z : X}

theorem release_curve (d : Setup) (u : Window S) (j i : Bool)
    (hn : S.gas.delta S.liquid.load < 0) (ht : 0 < z 0) (he : z 0 ≤ u.finish)
    (hx : z 1 ≤ S.water.v * z 0) :
    let B := sample (record d u) j i z
    ∃ x ∈ Icc S.water.d S.gas.d, B.p z = S.gas.a.p + x ∧
      B.v z 0 = S.gas.v - S.gas.post.curve (x-S.gas.d) ∧
      (S.gas.rear S.liquid.load * z 0 < z 1 → z 1 < S.gas.tip S.liquid.load * z 0 →
        x ∈ Ioo S.water.d S.gas.d) := by
  have hd : S.water.d < S.gas.d := sub_neg.mp hn
  rw [gas_sample d u j i hn ht he hx]
  dsimp only
  split
  · rename_i hr
    split
    · rename_i hl
      refine ⟨S.gas.d,⟨hd.le,le_rfl⟩,?_,?_,fun h => ((not_lt.mpr hl) h).elim⟩
      · change S.gas.post.P - S.gas.post.g.pInf = _
        rw [Fluid.P,add_sub_cancel_right]
        rfl
      rw [sub_self,Fluid.curve_zero,sub_zero]
      rfl
    rename_i hl
    have hl' : Fan.head S.gas.post S.gas.v < Fan.xi 0 0 z := by
      rw [←S.gas.rear_fan _ hn,Fan.xi,sub_zero,sub_zero,lt_div_iff₀ ht]
      exact lt_of_not_ge hl
    have hr' : Fan.xi 0 0 z ≤ Fan.tail S.gas.post S.gas.v (S.gas.delta S.liquid.load) := by
      rw [Fan.xi,sub_zero,sub_zero,div_le_iff₀ ht]
      rwa [Incident.tip,if_pos hn] at hr
    obtain ⟨y,hy,ey,hp,hv⟩ := subrelease _ _ (S.gas.range _) hn hl' hr'
    have hy' : S.water.d - S.gas.d ≤ y := hy.1
    have hm : S.water.d ≤ S.gas.d + y := by linarith only [hy']
    have hk : S.gas.d + y < S.gas.d := add_lt_of_neg_right _ hy.2
    refine ⟨S.gas.d+y,⟨hm,hk.le⟩,?_,?_,fun _ h => ⟨hm.lt_of_ne ?_,hk⟩⟩
    · change Fan.P S.gas.post S.gas.v (Fan.xi 0 0 z) - S.gas.post.g.pInf = _
      rw [hp,Fluid.P]
      change S.gas.a.p + S.gas.d + S.gas.post.g.pInf + y - S.gas.post.g.pInf = _
      ring
    · rw [add_sub_cancel_left]
      exact hv
    intro e
    have eq : S.gas.delta S.liquid.load = y := show S.water.d - S.gas.d = y by
      linarith only [e]
    rw [Incident.tip,if_pos hn,eq,ey,Fan.xi,sub_zero,sub_zero,div_mul_cancel₀ _ ht.ne'] at h
    exact lt_irrefl _ h
  rename_i hr
  refine ⟨S.water.d,⟨le_rfl,hd.le⟩,?_,?_,fun _ h => (hr h.le).elim⟩
  · change (S.gas.out S.liquid.load).P - (S.gas.out S.liquid.load).g.pInf = _
    rw [Fluid.P,add_sub_cancel_right,S.gas.out_p]
    rfl
  exact S.gas.speed _

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.subrelease
#print axioms Kasumi.Impact.Echo.release_curve
