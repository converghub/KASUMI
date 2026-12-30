import ImpactGermBlend

/-! A volume cutoff localizes the change near the downstream isochore.
A second cutoff turns it off whenever the energy at an intermediate
entropy fails to reach the identity region of the warp. This ensures
agreement on an open set even for a law that lacks joint continuity. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Filter Real Set
open scoped Topology ContDiff

def gate (u : Caloric) (δ R β H τ : ℝ) :=
  smoothTransition ((R-(τ-δ)^2)/R) *
  smoothTransition ((u.U τ β-H)/(u.U δ β-H))

variable {u v : Caloric} {δ R β L H a z : ℝ}

theorem gate_bounds (u : Caloric) (δ R β H τ : ℝ) : gate u δ R β H τ ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)⟩

theorem gate_center (hR : 0 < R) (hH : H < u.U δ β) : gate u δ R β H δ = 1 := by
  simp [gate,div_self hR.ne',div_self (sub_pos.mpr hH).ne']

theorem gate_smooth (δ R β H : ℝ) (hu : Smooth u) (p : ℝ × ℝ) (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => gate u δ R β H q.1) p := by
  have ho : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have ht : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => u.U q.1 β) p :=
    ((ho.contDiffOn_iff.mp hu) (a := (p.1,β)) hp).comp p
      (contDiffAt_fst.prodMk contDiffAt_const)
  have hv : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (R-(q.1-δ)^2)/R) p :=
    (contDiffAt_const.sub ((contDiffAt_fst.sub contDiffAt_const).pow 2)).div_const R
  exact (smoothTransition.contDiffAt.comp p hv).mul (smoothTransition.contDiffAt.comp p
    ((ht.sub (contDiffAt_const (c := H))).div_const (u.U δ β-H)))

/-- R is a squared radius. The protected lower energy L may be fixed
in advance provided both the old and requested energies exceed it. -/
structure Localized (u v : Caloric) (δ R β L H : ℝ) extends Preserves u v where
  off : ∀ τ s, R ≤ (τ-δ)^2 → v.U τ s = u.U τ s
  above : ∀ τ s, 0 < τ → β ≤ s → v.U τ s = u.U τ s
  lower : ∀ τ s, u.U τ s ≤ L → v.U τ s = u.U τ s
  upper : ∀ τ s, H ≤ u.U τ s → v.U τ s = u.U τ s
  floor : ∀ τ s, L < u.U τ s → L < v.U τ s

theorem localize (hR : 0 < R) (hH : H < u.U δ β)
    (hlx : L < u.U δ a) (hlz : L < z) (hhx : u.U δ a < H) (hhz : z < H) :
    ∃ v, Localized u v δ R β L H ∧ v.U δ a = z := by
  obtain ⟨f,hf⟩ := warp_exists hlx hlz hhx hhz
  let w := gate u δ R β H
  have hw := gate_bounds u δ R β H
  let v := changeEnergy u hf.increasing hw
  have he (τ s : ℝ) : v.U τ s = blend (w τ) f (u.U τ s) := rfl
  have h0 (τ s : ℝ) (h : w τ = 0) : v.U τ s = u.U τ s := by simp [he,h,blend]
  have hhi (τ s : ℝ) (h : H ≤ u.U τ s) : v.U τ s = u.U τ s :=
    blend_fixed _ (hf.upper _ h)
  refine ⟨v,⟨change_preserves hf.increasing hw hf.smooth hf.positive (gate_smooth δ R β H),
    fun τ s h => ?_,fun τ s hτ hs => ?_,fun τ s h => blend_fixed _ (hf.lower _ h),
    hhi,fun τ s h => ?_⟩,?_⟩
  · apply h0
    exact mul_eq_zero_of_left (smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hR.le)) _
  · rcases le_total H (u.U τ β) with h|h
    · exact hhi τ s (h.trans ((u.increases τ hτ).monotone hs))
    apply h0
    exact mul_eq_zero_of_right _ (smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_pos.mpr hH).le))
  · exact (blend_fixed (w τ) (hf.lower L le_rfl)).symm.trans_lt
      (blend_increasing (hw τ) hf.increasing h)
  rw [he,blend,show w δ = 1 from gate_center hR hH,hf.sends]
  ring

theorem off_germ (h : Localized u v δ R β L H) {τ : ℝ} (hτ : R < (τ-δ)^2) (s : ℝ) :
    Agrees u v τ s := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => (p.1-δ)^2) (τ,s) :=
    (continuousAt_fst.sub continuousAt_const).pow 2
  filter_upwards [continuousAt_const.eventually_lt hc hτ] with p hp
  exact h.off _ _ hp.le

theorem above_germ (h : Localized u v δ R β L H) {τ s : ℝ} (hτ : 0 < τ) (hs : β < s) :
    Agrees u v τ s := by
  have h₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (τ,s), 0 < p.1 :=
    continuousAt_const.eventually_lt continuousAt_fst hτ
  have h₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (τ,s), β < p.2 :=
    continuousAt_const.eventually_lt continuousAt_snd hs
  filter_upwards [h₁,h₂] with p h₁' h₂'
  exact h.above _ _ h₁' h₂'.le

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.gate_bounds
#print axioms Kasumi.Impact.Interface.Germ.gate_center
#print axioms Kasumi.Impact.Interface.Germ.gate_smooth
#print axioms Kasumi.Impact.Interface.Germ.localize
#print axioms Kasumi.Impact.Interface.Germ.off_germ
#print axioms Kasumi.Impact.Interface.Germ.above_germ
