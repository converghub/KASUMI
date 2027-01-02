import medium_ann_tail
import medium_acc_unique

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

open Driven

variable {M b c r K : ℝ} {R V Q U : ℝ → ℝ}

theorem lift_rate (h : Layer K R V r) (hw : 2*r ≤ V r)
    (hs : (V r-2*r)^2 < K*R r) :
    0 < gap (liftLayer K R V r) ∧
    HasDerivAt (liftLayer K R V) (driftR (liftLayer K R V r)) r := by
  obtain ⟨hr,_,q,v,hq,hv,hm,hp⟩ := h
  have he : gap (liftLayer K R V r) = K*R r-(V r-2*r)^2 := by
    simp only [gap,liftLayer,ahead,max_eq_left (sub_nonneg.mpr hw)]
    ring
  have hz := sub_pos.mpr hs
  have hd := hasDerivAt_id' r
  have hW := hv.sub (hd.const_mul 2)
  have hB := (hq.const_mul K).add ((hW.pow 2).div_const 2)
  refine ⟨he.symm ▸ hz,(hd.prodMk (hW.prodMk hB)).congr_deriv ?_⟩
  simp only [driftR, spread, rhs, he]
  simp only [turn,ahead,liftLayer,max_eq_left (sub_nonneg.mpr hw),Prod.mk.injEq,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  refine ⟨trivial,?_,?_⟩
  · have ha : (v-2+4)*(K*R r-(V r-2*r)^2) =
        (V r-2*r)*(2*r-(V r-2*r)) - K*R r*V r/r := by
      rw [mul_div_assoc]
      linear_combination (norm := (field_simp; ring)) K * hm - (V r-2*r) * hp
    field_simp at ha ⊢
    linear_combination (K*R r-(V r-2*r)^2)*ha
  · linear_combination hp

theorem forward_of_wall {a : ℝ}
    (hl : ∀ r ∈ Icc a c, Layer K Q U r) (hw : U c = 2*c) :
    ∀ r ∈ Ico a c, 2*r < U r := by
  let j := fun x => x * Q x*(U x-2*x)
  have hd (x) (hx : x ∈ Icc a c) : HasDerivAt j (-6*x*Q x) x := by
    obtain ⟨hr,_,_,_,hq,hu,hm,_⟩ := hl _ hx
    refine (((hasDerivAt_id' x).mul hq).mul (hu.sub ((hasDerivAt_id' x).const_mul 2))).congr_deriv ?_
    linear_combination (norm := (field_simp; ring)) x*hm
  have ha : StrictAntiOn j (Icc a c) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a c)
      (fun x h => (hd x h).continuousAt.continuousWithinAt) ?_
    intro x hx
    have h := interior_subset hx
    rw [(hd x h).deriv]
    have hp := mul_pos (hl _ h).1 (hl _ h).2.1
    linarith
  intro x hx
  have h := Ico_subset_Icc_self hx
  have hp := ha h (right_mem_Icc.mpr (hx.1.trans hx.2.le)) hx.2
  simp only [j,hw,sub_self,mul_zero] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (mul_pos (hl _ h).1 (hl _ h).2.1).le)

theorem lift_cont {a : ℝ} (hl : ∀ r ∈ Icc a c, Layer K Q U r) :
    ContinuousOn (liftLayer K Q U) (Icc a c) := by
  intro x hx
  obtain ⟨_,_,_,_,hq,hu,_⟩ := hl _ hx
  have hw : ContinuousAt (fun r => U r - 2*r) x := hu.continuousAt.sub (continuousAt_const.mul continuousAt_id)
  apply ContinuousAt.continuousWithinAt
  exact continuousAt_id.prodMk
    (hw.prodMk ((continuousAt_const.mul hq.continuousAt).add ((hw.pow 2).div_const 2)))

theorem lift_eq {a d : ℝ} (hk : 0 < K)
    (hl : ∀ r ∈ Icc a d, Layer K R V r)
    (hs : ∀ r ∈ Icc a d, (V r-2*r)^2 < K*R r)
    (hf : ∀ r ∈ Ico a d, 2*r < V r)
    (hg : ∀ r ∈ Icc a d, Layer K Q U r)
    (hu : ∀ r ∈ Ico a d, 2*r < U r)
    (hq : Q a = R a) (hv : U a = V a) :
    ∀ r ∈ Icc a d, R r = Q r ∧ V r = U r := by
  let x := liftLayer K R V
  let y := liftLayer K Q U
  have cx : ContinuousOn x (Icc a d) := lift_cont hl
  have cy : ContinuousOn y (Icc a d) := lift_cont hg
  have hc : IsClosed ({t | x t = y t} ∩ Icc a d) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq cx cy
  have hi : x a = y a := by simp only [x,y,liftLayer,hq,hv]
  have he : Icc a d ⊆ {t | x t = y t} := by
    refine hc.Icc_subset_of_forall_mem_nhdsWithin hi ?_
    rintro t ⟨ht,h⟩
    change x t = y t at ht
    have h' := Ico_subset_Icc_self h
    have hp : 0 < gap (x t) := (lift_rate (hl _ h') (hf _ h).le (hs _ h')).1
    obtain ⟨L,S,hS,hL⟩ := drift_lip hp.ne' (hl _ h').1
    have hx := (cx t h') hS
    have hy := (cy t h') (ht ▸ hS : S ∈ 𝓝 (y t))
    obtain ⟨_,_,_,_,hdq,hdu,_⟩ := hg _ h'
    have hy' : (U t-2*t)^2 < K*Q t := by
      rw [ht] at hp
      simp only [y,gap,liftLayer,ahead,max_eq_left (sub_nonneg.mpr (hu _ h).le)] at hp
      linarith
    have hp' : {u | (U u-2*u)^2 < K*Q u} ∈ 𝓝 t := by
      have hl' : ContinuousAt (fun u => (U u-2*u)^2) t :=
        (hdu.continuousAt.sub (continuousAt_const.mul continuousAt_id)).pow 2
      have hr' : ContinuousAt (fun u => K*Q u) t := continuousAt_const.mul hdq.continuousAt
      exact (hl'.eventually_lt hr' hy')
    have ha : Icc a d ∈ 𝓝[≥] t := Icc_mem_nhdsGE_of_mem h
    obtain ⟨s,hs',hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
      (inter_mem (mem_nhdsWithin_of_mem_nhds hp')
        (inter_mem (nhdsWithin_le_of_mem ha (inter_mem hx hy)) ha))
    have hts : Icc t s ⊆ Icc a d := fun _ hz => (hsub hz).2.2
    have htd : Ico t s ⊆ Ico a d := fun _ hz =>
      ⟨h.1.trans hz.1,hz.2.trans_le (hts (right_mem_Icc.mpr hs'.le)).2⟩
    have hh := ODE_solution_unique_of_mem_Icc_right (v := fun _ => driftR) (s := fun _ => S)
      (fun _ _ => hL) (cx.mono hts)
      (fun _ hz => (lift_rate (hl _ (Ico_subset_Icc_self (htd hz)))
        (hf _ (htd hz)).le (hs _ (Ico_subset_Icc_self (htd hz)))).2.hasDerivWithinAt)
      (fun _ hz => (hsub (Ico_subset_Icc_self hz)).2.1.1) (cy.mono hts)
      (fun _ hz => (lift_rate (hg _ (Ico_subset_Icc_self (htd hz)))
        (hu _ (htd hz)).le (hsub (Ico_subset_Icc_self hz)).1).2.hasDerivWithinAt)
      (fun _ hz => (hsub (Ico_subset_Icc_self hz)).2.1.2) ht
    exact mem_of_superset (Icc_mem_nhdsGT hs') (fun _ hz => hh hz)
  intro r hr
  have same : x r = y r := he hr
  simp only [x,y,liftLayer,Prod.mk.injEq,true_and] at same
  have hv' : V r = U r := by linarith [same.1]
  rw [hv'] at same
  exact ⟨mul_left_cancel₀ hk.ne' (add_right_cancel same.2),hv'⟩

/-- Only the equations and data are imposed on the second layer. Its
subsonicity and the sign of its relative speed are consequences. -/
theorem wall_unique (hM : 1 < M) (h : RingTail M b R V)
    (hc : front M ≤ c) (hl : ∀ r ∈ Icc (front M) c, Layer (tailK M) Q U r)
    (hq : Q (front M) = ratio M) (hv : U (front M) = slip M + 2*front M)
    (hw : U c = 2*c) :
    b = c ∧ EqOn R Q (Icc (front M) b) ∧ EqOn V U (Icc (front M) b) := by
  have hu := forward_of_wall hl hw
  have he := lift_eq (tailK_pos hM) (d:=min b c)
    (fun _ hr => h.eqs _ ⟨hr.1,hr.2.trans (min_le_left _ _)⟩)
    (fun _ hr => h.sub _ ⟨hr.1,hr.2.trans (min_le_left _ _)⟩)
    (fun _ hr => h.forward _ ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩)
    (fun _ hr => hl _ ⟨hr.1,hr.2.trans (min_le_right _ _)⟩)
    (fun _ hr => hu _ ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩)
    (hq.trans h.density.symm) (hv.trans h.velocity.symm)
  rcases lt_trichotomy b c with hlt|rfl|hgt
  · have hv' := (he b ⟨h.width.le,le_min le_rfl hlt.le⟩).2
    exact False.elim ((hu b ⟨h.width.le,hlt⟩).ne (h.wall.symm.trans hv'))
  · rw [min_self] at he
    exact ⟨rfl,fun _ hr => (he _ hr).1,fun _ hr => (he _ hr).2⟩
  · have hv' := (he c ⟨hc,le_min hgt.le le_rfl⟩).2
    exact False.elim ((h.forward c ⟨hc,hgt⟩).ne (hw.symm.trans hv'.symm))

theorem tail_unique (hM : 1 < M) (h : RingTail M b R V) (g : RingTail M c Q U) :
    b = c ∧ EqOn R Q (Icc (front M) b) ∧ EqOn V U (Icc (front M) b) :=
  wall_unique hM h g.width.le g.eqs g.density g.velocity g.wall

end Kasumi.FreeBoundary.Medium.Annulus
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.lift_rate
#print axioms Kasumi.FreeBoundary.Medium.Annulus.forward_of_wall
#print axioms Kasumi.FreeBoundary.Medium.Annulus.lift_cont
#print axioms Kasumi.FreeBoundary.Medium.Annulus.lift_eq
#print axioms Kasumi.FreeBoundary.Medium.Annulus.wall_unique
#print axioms Kasumi.FreeBoundary.Medium.Annulus.tail_unique
