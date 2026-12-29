import ImpactAtlasLocalize

/-! A smooth sequence eventually takes the exactly optimal sign almost
everywhere, with no regularity assumed of the sign sets beyond measurability. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

abbrev Space (d : ℕ) := Fin d → ℝ

variable {d : ℕ} {A : Set (Space d)}

theorem exhaust_finite (ha : MeasurableSet A) (hm : volume A ≠ ⊤) :
    ∃ K : ℕ → Set (Space d), (∀ n, IsCompact (K n) ∧ K n ⊆ A) ∧
      ∀ᵐ x ∂volume, x ∈ A → ∃ n, x ∈ K n := by
  choose K hs hc hl using fun n : ℕ =>
    ha.exists_isCompact_diff_lt hm
      (ENNReal.ofReal_pos.mpr (div_pos zero_lt_one (scale_pos n))).ne'
  refine ⟨K,fun n => ⟨hc n,hs n⟩,?_⟩
  have h : volume (A \ ⋃ n, K n) = 0 := by
    have he := ENNReal.tendsto_ofReal (scale_lim.const_div_atTop 1)
    rw [ENNReal.ofReal_zero] at he
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto' he fun n =>
      (measure_mono (Set.diff_subset_diff_right (subset_iUnion K n))).trans (hl n).le)
  filter_upwards [measure_zero_iff_ae_nmem.mp h] with x hx he
  exact mem_iUnion.mp (by by_contra e; exact hx ⟨he,e⟩)

theorem exhaust (ha : MeasurableSet A) :
    ∃ K : ℕ → Set (Space d), (∀ n, IsClosed (K n) ∧ K n ⊆ A) ∧
      ∀ᵐ x ∂volume, x ∈ A → ∀ᶠ n in atTop, x ∈ K n := by
  let μ : Measure (Space d) := volume
  choose K hk he using fun i => exhaust_finite (ha.inter (measurableSet_spanningSets μ i))
    (ne_top_of_le_ne_top (measure_spanningSets_lt_top μ i).ne (measure_mono inter_subset_right))
  let L := fun n : ℕ => ⋃ i ∈ Finset.Iic n, ⋃ j ∈ Finset.Iic n, K i j
  refine ⟨L,fun n => ⟨?_,?_⟩,?_⟩
  · exact isClosed_biUnion_finset fun i _ =>
      isClosed_biUnion_finset fun j _ => (hk i j).1.isClosed
  · exact iUnion₂_subset fun i _ => iUnion₂_subset fun j _ => (hk i j).2.trans inter_subset_left
  filter_upwards [ae_all_iff.mpr he] with x hx hxA
  obtain ⟨i,hi⟩ := mem_iUnion.mp
    (show x ∈ ⋃ i, spanningSets μ i by rw [iUnion_spanningSets]; exact mem_univ _)
  obtain ⟨j,hj⟩ := hx i ⟨hxA,hi⟩
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j] with n h₁ h₂
  exact mem_iUnion₂.mpr ⟨i,Finset.mem_Iic.mpr h₁,mem_iUnion₂.mpr
    ⟨j,Finset.mem_Iic.mpr h₂,hj⟩⟩

structure Mask (u : Space d → ℝ) : Prop where
  smooth : ContDiff ℝ 1 u
  bound : ∀ x, |u x| ≤ 1

theorem separate {P N : Set (Space d)} (hp : IsClosed P) (hn : IsClosed N)
    (hs : P ⊆ Nᶜ) :
    ∃ u, Mask u ∧ (∀ x ∈ P, u x = 1) ∧ ∀ x ∈ N, u x = -1 := by
  obtain ⟨f,hf,hr,he,hg⟩ := exists_msmooth_support_eq_eq_one_iff
    (modelWithCornersSelf ℝ (Space d)) hn.isOpen_compl hp hs
  refine ⟨fun x => 2*f x-1,⟨(contDiff_const.mul
    (hf.contDiff.of_le (by norm_num))).sub contDiff_const,fun x => ?_⟩,
    fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨h₁,h₂⟩ := hr (mem_range_self (f := f) x)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · norm_num [(hg x).mp hx]
  have h : f x = 0 := by
    rw [←Function.nmem_support,he]
    exact not_not_intro hx
  simp [h]

theorem align {f : Space d → ℝ} (hf : Measurable f) :
    ∃ u : ℕ → Space d → ℝ, (∀ n, Mask (u n)) ∧
      ∀ᵐ x ∂volume, ∀ᶠ n in atTop, f x * u n x = |f x| := by
  obtain ⟨P,hp,ep⟩ := exhaust (measurableSet_le (measurable_const (a := 0)) hf)
  obtain ⟨N,hn,en⟩ := exhaust (measurableSet_lt hf (measurable_const (a := 0)))
  have hd (n : ℕ) : P n ⊆ (N n)ᶜ :=
    fun x hx hy => not_lt.mpr (show 0 ≤ f x from (hp n).2 hx) ((hn n).2 hy)
  choose u hu pu nu using fun n => separate (hp n).1 (hn n).1 (hd n)
  refine ⟨u,hu,?_⟩
  filter_upwards [ep,en] with x h₁ h₂
  rcases lt_or_ge (f x) 0 with h|h
  · filter_upwards [h₂ h] with n hn
    rw [nu n x hn,abs_of_neg h,mul_neg_one]
  filter_upwards [h₁ h] with n hn
  rw [pu n x hn,abs_of_nonneg h,mul_one]

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.exhaust_finite
#print axioms Kasumi.Impact.Atlas.exhaust
#print axioms Kasumi.Impact.Atlas.separate
#print axioms Kasumi.Impact.Atlas.align
