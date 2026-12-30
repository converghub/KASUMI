import ImpactCoarseStrips

/-! For unrestricted cells, knowing their normal extent alone yields
an optimal supremum. The witnesses use separated pairs of subvolumes.
Connected or prismatic meshes can obey sharper estimates. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory Finset Filter
open scoped Topology

def diameterSet (f : Frame) (l r H : ℝ) : Set ℝ :=
  {v | ∃ (n : ℕ) (m : Fin n → Measure Vec),
    slab l r = ∑ j, m j ∧ (∀ j, Width 0 H (m j)) ∧ v = ∑ j, variance f (m j) 0}

variable {l r x H δ : ℝ} {f : Frame} {D : Front} {n : ℕ}

theorem diameter_member {C : Type} [Fintype C] {m : C → Measure Vec}
    (hp : slab l r = ∑ j, m j) (hw : ∀ j, Width 0 H (m j)) (f : Frame) :
    (∑ j, variance f (m j) 0) ∈ diameterSet f l r H := by
  let e := (Fintype.equivFin C).symm
  exact ⟨_,fun i => m (e i),hp.trans (e.sum_comp m).symm,fun i => hw (e i),
    (e.sum_comp (fun j => variance f (m j) 0)).symm⟩

theorem equal_volume_cost (D : Front) (h : 0 < δ) :
    jumpCost D δ δ = δ * jumpCost D 1 1 := by
  have h₁ := D.left
  have h₂ := D.right
  have hs : 0 < D.a + D.b := add_pos h₁ h₂
  unfold jumpCost cutMass
  rw [←add_mul,mul_one,mul_one]
  field_simp
  ring

theorem packed_bound (hm : Moments f (slab l r)) (hc : Cut f (slab l r) 0 D (Plane x))
    (hl : H ≤ x-l) (hr : H ≤ r-x) (hd : 0 < δ) (he : (n+1:ℝ)*δ = H) :
    ∃ v ∈ diameterSet f l r H, (H-δ)*jumpCost D 1 1 ≤ v := by
  have hh : 0 < H := he ▸ mul_pos (by positivity) hd
  have hw : (n:ℝ)*δ = H-δ := by linarith only [he]
  have hp : 0 ≤ (n:ℝ)*δ := by positivity
  have ha : l ≤ x-n*δ := by linarith only [hw,hl,hd]
  have hb : x+n*δ ≤ r := by linarith only [hw,hr,hd]
  obtain ⟨p,u,hu,hp'⟩ := edge_tiling hh ha
  obtain ⟨q,v,hv,hq'⟩ := edge_tiling hh hb
  let C := (Fin p ⊕ Fin q) ⊕ Fin n
  let m : C → Measure Vec := Sum.elim (Sum.elim u v) (paired x δ n)
  have ha' : x-n*δ ≤ x+n*δ := (sub_le_self _ hp).trans (le_add_of_nonneg_right hp)
  have hs : slab l r = ∑ j, m j := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    change slab l r = ((∑ j, u j) + ∑ j, v j) + ∑ j, paired x δ n j
    rw [←hu,←hv,paired_span _ hd.le,add_right_comm,
      ←slab_join ha ha',←slab_join (ha.trans ha') hb]
  have hwidth : ∀ j, Width 0 H (m j) := by
    rintro ((i|i)|i)
    · exact hp' i
    · exact hq' i
    exact paired_width x i hd.le he
  refine ⟨_,diameter_member hs hwidth f,?_⟩
  have hpair (j : Fin n) : variance f (m (Sum.inr j)) 0 = δ * jumpCost D 1 1 := by
    have hc' := cut_mono hc (piece_le hs (Sum.inr j))
    rw [cut_variance (moments_piece hm hs (Sum.inr j)) hc']
    change jumpCost D ((paired x δ n j).real (Plane x)) ((paired x δ n j).real (Plane x)ᶜ) = _
    rw [(paired_volumes x j hd.le).1,(paired_volumes x j hd.le).2,equal_volume_cost D hd]
  rw [Fintype.sum_sum_type]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg fun _ _ => variance_nonneg (moments_piece hm hs _) _
  simp only [hpair,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,hw]
  exact le_rfl

theorem diameter_supremum (hm : Moments f (slab l r)) (hc : Cut f (slab l r) 0 D (Plane x))
    (hh : 0 < H) (hl : H ≤ x-l) (hr : H ≤ r-x) :
    IsLUB (diameterSet f l r H) (jumpCost D H H) := by
  constructor
  · rintro _ ⟨n,m,hp,hw,rfl⟩
    exact oblique_bound hm hc hp hh.le hw
  intro b hb
  rw [equal_volume_cost D hh]
  let δ : ℕ → ℝ := fun n => H * (1/((n:ℝ)+1))
  have ht : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul H
  have ht' : Tendsto (fun n => (H-δ n) * jumpCost D 1 1) atTop (𝓝 (H*jumpCost D 1 1)) := by
    simpa only [sub_zero] using (ht.const_sub H).mul_const (jumpCost D 1 1)
  apply le_of_tendsto ht'
  filter_upwards with n
  have hh' : (n+1:ℝ)*δ n = H := by
    unfold δ
    field_simp
  obtain ⟨v,hv,hg⟩ := packed_bound hm hc hl hr (show 0 < δ n by unfold δ; positivity) hh'
  exact hg.trans (hb hv)

theorem incident_supremum (d : Setup) {S : Stack} (w : Window S) (i j : Bool)
    (h : S.Oriented) {t : ℝ} (ht : w.start < t) (he : t < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℝ, 0 < H → H ≤ ε →
      IsLUB (diameterSet (stateAt d w i j t) w.left 0 H)
        (H * S.gas.d^2 / (2 * (2*S.gas.a.K S.gas.d - S.gas.d))) := by
  have hl := w.initial.trans_lt (mul_lt_mul_of_pos_left ht S.gas.speed_pos)
  have hr := mul_neg_of_pos_of_neg S.gas.speed_pos he
  have hc := gas_layer d w i j h ⟨ht.le,he.le⟩
  refine ⟨_,lt_min (sub_pos.mpr hl) (sub_pos.mpr hr),fun _ hh hs => ?_⟩
  rw [←oblique_pressure _ hh]
  exact diameter_supremum hc.moments hc.cut hh (le_min_iff.mp hs).1 (le_min_iff.mp hs).2

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.diameter_member
#print axioms Kasumi.Impact.Coarse.equal_volume_cost
#print axioms Kasumi.Impact.Coarse.packed_bound
#print axioms Kasumi.Impact.Coarse.diameter_supremum
#print axioms Kasumi.Impact.Coarse.incident_supremum
