import FiniteWidthResponseCrest

/-! Shortening the right endpoint of a violating interval preserves strict failure. An interior maximizer would contradict the bound when a window crosses a crest. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

variable {f : ℕ → ℝ} {a b c : ℝ}

theorem narrow_over (hb : Budget p B 1 1)
    (ha : 0≤a) (hx : a≤x) (hx' : x≤b) (hb' : b≤B) (hw : b-a≤1)
    (he : 1<2*p.eval x-p.eval a-p.eval b) :
    ∃ y, x<y ∧ y<b ∧ y-a<1 ∧ 1<2*p.eval x-p.eval a-p.eval y := by
  have ht : x<b := by
    refine lt_of_le_of_ne hx' ?_
    intro h
    rw [h] at he
    linarith only [he,(abs_le.mp (hb _ _ ha (hx.trans hx') hb' hw)).2]
  have ho : {z | 1<2*p.eval x-p.eval a-p.eval z} ∈ 𝓝 b :=
    (isOpen_lt continuous_const (continuous_const.sub p.continuous)).mem_nhds he
  obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp ho
  obtain ⟨y,hy,hy'⟩ := exists_between (max_lt hl ht)
  obtain ⟨hly,hxy⟩ := max_lt_iff.mp hy
  exact ⟨y,hxy,hy',by linarith only [hy',hw],hs ⟨hly,hy'.trans hu⟩⟩

theorem peak_over (hb : Budget p B 1 1)
    (ha : 0≤a) (hx : a≤x) (hx' : x≤b) (hb' : b≤B) (hw : b-a≤1)
    (he : 1<2*p.eval x-p.eval a-p.eval b) :
    ∃ c, a<c ∧ c<b ∧ (derivative p).eval c=0 ∧ p.eval a<p.eval c ∧
      1<2*p.eval c-p.eval a-p.eval b := by
  have hx₀ : x∈Icc a b := ⟨hx,hx'⟩
  obtain ⟨c,hc,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_,hx₀⟩ p.continuousOn
  have he' : 1<2*p.eval c-p.eval a-p.eval b := by linarith only [he,show p.eval x≤p.eval c from hm hx₀]
  have hu := (abs_le.mp (hb a c ha hc.1 (hc.2.trans hb') (by linarith only [hw,hc.2]))).2
  have hv := (abs_le.mp (hb c b (ha.trans hc.1) hc.2 hb' (by linarith only [hw,hc.1]))).1
  have ha' : p.eval a<p.eval c := by linarith only [he',hv]
  have hd : a<c := lt_of_le_of_ne hc.1 (fun h => ha'.ne (congrArg p.eval h))
  have hd' : c<b := by
    refine lt_of_le_of_ne hc.2 ?_
    intro h
    rw [←h] at he'
    linarith only [hu,he']
  refine ⟨c,hd,hd',?_,ha',he'⟩
  rw [←Polynomial.deriv]
  exact (hm.isLocalMax (Icc_mem_nhds hd hd')).deriv_eq_zero

theorem endpoint_upper (hf : Split (derivative p) n f) (hc : (derivative p).coeff n≠0)
    (hm : Mesh n f) (hs : ∀ i, i<n → 1≤f i ∧ f i+1≤B) (hb : Budget p B 1 1)
    (ha : 0≤a) (hx : a≤x) (hx' : x≤b) (hb' : b≤B) (hw : b-a≤1) :
    2*p.eval x-p.eval a-p.eval b≤1 := by
  by_contra! he
  obtain ⟨y,hy,hy',hy'',hh⟩ := narrow_over hb ha hx hx' hb' hw he
  obtain ⟨c,ha',hc',hd,he',hh'⟩ := peak_over hb ha hx hy.le (hy'.le.trans hb') hy''.le hh
  obtain ⟨i,hi,rfl⟩ := no_others hf hc hd
  have hp := sub_pos.mpr (hx.trans_lt hy)
  have h₁ := (abs_le.mp (hb (f i-(y-a)) (f i) (by linarith only [(hs i hi).1,hy''])
    (sub_le_self _ hp.le) (by linarith only [(hs i hi).2]) (by linarith only [hy'']))).2
  have h₂ := (abs_le.mp (hb (f i) (f i+(y-a)) (by linarith only [(hs i hi).1])
    (le_add_of_nonneg_right hp.le) (by linarith only [(hs i hi).2,hy''])
    (by linarith only [hy'']))).1
  have ht := crest_control hf hc hm hi hp hy'' (by linarith only [hc']) ha' he' h₁
    (by linarith only [h₂])
  rw [show a+(y-a)=y by ring] at ht
  exact not_le_of_gt hh' ht

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.narrow_over
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.peak_over
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.endpoint_upper
