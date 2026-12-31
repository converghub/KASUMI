import ImpactGermProbes

/-! Every permitted target in a calibration gap is reached while keeping
full germs at all calibrated states. The same construction keeps the
upstream isochore and the downstream trace. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Filter Set
open scoped Topology

variable {K : Set (ℝ × ℝ)} {u v : Caloric} {τ δ a b g R β L H : ℝ}

theorem energy_germ (hu : Smooth u) (h : Localized u v δ R β L H)
    (hτ : 0 < τ) (he : u.U τ a < L ∨ H < u.U τ a) : Agrees u v τ a := by
  have hc := state_continuous hu hτ a
  rcases he with hl|hh
  · filter_upwards [hc.eventually_lt continuousAt_const hl] with p hp
    exact h.lower _ _ hp.le
  filter_upwards [continuousAt_const.eventually_lt hc hh] with p hp
  exact h.upper _ _ hp.le

theorem gap_tune (hu : Smooth u) (hδ : 0 < δ) (hv : τ ≠ δ) (hs : a < b)
    (hg : 0 < g) (ho : Gap K u δ a (u.U δ b - g)) :
    ∃ v, Tuned u v τ δ a b g ∧ GermsOn K u v := by
  obtain ⟨R,L,H,hR,hL,hH,hk⟩ := ho
  let D := min R (min ((τ-δ)^2/2) (δ^2/2))
  have h₁ := sq_pos_of_ne_zero (sub_ne_zero.mpr hv)
  have h₂ := sq_pos_of_pos hδ
  have hD : 0 < D := lt_min hR (lt_min (half_pos h₁) (half_pos h₂))
  have hD' : D ≤ min ((τ-δ)^2/2) (δ^2/2) := min_le_right _ _
  have hd₁ := (hD'.trans (min_le_left _ _)).trans_lt (half_lt_self h₁)
  have hd₂ := (hD'.trans (min_le_right _ _)).trans_lt (half_lt_self h₂)
  obtain ⟨M,hM,hM'⟩ := exists_between (max_lt (u.increases δ hδ hs) (sub_lt_self _ hg))
  have hc : min H M < u.U δ b := (min_le_right _ _).trans_lt hM'
  obtain ⟨hx,hz⟩ := max_lt_iff.mp (lt_min hH hM)
  obtain ⟨v,hm,he⟩ := localize hD hc (lt_min_iff.mp hL).1 (lt_min_iff.mp hL).2 hx hz
  refine ⟨v,⟨hm.toPreserves,off_germ hm hd₁,energy_germ hu hm hδ (Or.inr hc),he⟩,?_⟩
  rintro ⟨t,s⟩ ht
  rcases le_or_gt ((t-δ)^2) D with hp|hp
  · have hpos : 0 < t := by
      have hlow := (abs_lt.mp (abs_lt_of_sq_lt_sq (hp.trans_lt hd₂) hδ.le)).1
      linarith only [hlow]
    apply energy_germ hu hm hpos
    exact (hk (t,s) ht (hp.trans (min_le_left _ _))).imp_right
      (fun h => (min_le_left _ _).trans_lt h)
  exact off_germ hm hp s

theorem gap_window (hu : Smooth u) (hδ : 0 < δ) (hn : (δ,a) ∉ closure K) :
    ∃ L H, L < u.U δ a ∧ u.U δ a < H ∧ ∀ z, L < z → z < H → Gap K u δ a z := by
  obtain ⟨R,L,H,hR,hL,hH,hk⟩ := gap_required hu hu hδ (fun _ _ => rfl) hn
  rw [min_self] at hL
  rw [max_self] at hH
  exact ⟨L,H,hL,hH,fun _ hl hh => ⟨R,L,H,hR,lt_min hL hl,max_lt hH hh,hk⟩⟩

theorem calibrated_window (hu : Smooth u) (hδ : 0 < δ) (hv : τ ≠ δ) (hs : a < b)
    (hn : (δ,a) ∉ closure K) :
    ∃ L H, L < u.U δ a ∧ u.U δ a < H ∧ H ≤ u.U δ b ∧
      ∀ z, L < z → z < H → ∃ v, Tuned u v τ δ a b (u.U δ b - z) ∧ GermsOn K u v := by
  obtain ⟨L,H,hL,hH,hk⟩ := gap_window hu hδ hn
  refine ⟨L,min H (u.U δ b),hL,lt_min hH (u.increases δ hδ hs),min_le_right _ _,?_⟩
  intro z hl hh
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh
  exact gap_tune hu hδ hv hs (sub_pos.mpr h₂) (by rw [sub_sub_cancel]; exact hk z hl h₁)

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.energy_germ
#print axioms Kasumi.Impact.Interface.Germ.gap_tune
#print axioms Kasumi.Impact.Interface.Germ.gap_window
#print axioms Kasumi.Impact.Interface.Germ.calibrated_window
