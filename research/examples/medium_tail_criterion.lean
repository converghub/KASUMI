import medium_tail_flat
import medium_tail_layers

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open Global
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem pressure_excludes {L : Kernel H} {b : Body} {a : H}
    (h : ThickLevels b (vol L a)) (E : ℝ) :
    ∀ᶠ z in 𝓝 a, z ∈ Good L b.region →
      E < ∫ X, b.pressure / vol L z X ∂b.vol := by
  have hp := b.positive
  obtain ⟨d,hd,hf⟩ := h
  have hc : Continuous (vol L a) :=
    (smooth_vol L).continuous.comp (f:=fun x : Vec => (a,x))
      ((continuous_const (y:=a)).prodMk continuous_id)
  obtain ⟨n,hn⟩ := exists_nat_gt (4 * E / b.pressure / d)
  obtain ⟨g,hg,hi,⟨_,hl⟩,δ,hδ,he⟩ := pile b hc hf n
  let F := fun z X => vol L a X + δ - vol L z X
  have hu : Continuous (Function.uncurry F) :=
    ((hc.comp continuous_snd).add continuous_const).sub (smooth_vol L).continuous
  have ha : a ∈ {q | ∀ X ∈ b.region, 0 < F q X} :=
    fun X _ => sub_pos.mpr (lt_add_of_pos_right _ hδ)
  filter_upwards [(all_open hu b.compact).mem_nhds ha] with z hz
  intro hv
  have hcomp : (∫ X, b.pressure * g X ∂b.vol) ≤
      ∫ X, 4 * (b.pressure / vol L z X) ∂b.vol := by
    apply integral_mono_ae (hg.const_mul _) ((pressure_integrable L b hv).const_mul _)
    refine b.vol_inside.mono fun X hX => ?_
    have hm : g X * vol L z X ≤ 4 := (mul_le_mul_of_nonneg_left
      (sub_pos.mp (hz X hX)).le (hl X).1).trans (he X)
    change b.pressure * g X ≤ 4 * (b.pressure / vol L z X)
    rw [← mul_div_assoc,le_div_iff₀ (hv X hX),mul_assoc,mul_comm (4:ℝ) b.pressure]
    exact mul_le_mul_of_nonneg_left hm hp.le
  rw [integral_const_mul,integral_const_mul] at hcomp
  have hlo := ((div_lt_iff₀ hp).mp ((div_lt_iff₀ hd).mp hn))
  rw [mul_comm _ b.pressure] at hlo
  exact lt_of_mul_lt_mul_left
    ((hlo.trans_le (mul_le_mul_of_nonneg_left hi hp.le)).trans_le hcomp) (by norm_num)

def LevelControl (L : Kernel H) (b : Body) :=
  ∀ a ∈ closure (Good L b.region), ∀ p ∈ b.region, vol L a p = 0 → ThickLevels b (vol L a)

variable [CompleteSpace H] {S : System H} {q v : H} {T : ℝ}

theorem level_horizon (h : LevelControl S.L S.b) (hq : q ∈ Good S.L S.b.region)
    (v : H) (hT : 0 ≤ T) : ∃ x, Weak S q v T x := by
  by_contra hn
  obtain ⟨t,ht,x,hx,a,ha,p,hp,hz⟩ := (Medium.collapse_iff S hq v hT).mp hn
  have hg : ∀ᶠ s in 𝓝[<] t, (x s).1 ∈ Good S.L S.b.region := by
    filter_upwards [Ico_mem_nhdsLT ht.1] with s hs
    exact ((hx s hs).2 s (right_mem_Icc.mpr hs.1)).1
  have hc := mem_closure_of_tendsto ha hg
  have hi := ha.eventually (pressure_excludes (h a hc p hp hz) (budget S q v T))
  obtain ⟨s,hs,hn',hu⟩ := ((eventually_mem_set.mpr (Ico_mem_nhdsLT ht.1)).and
    (hg.and hi)).exists
  have he := right_mem_Icc.mpr hs.1
  exact not_le_of_gt (hu hn') ((pressure_stored hn').trans
    (stored_budget (hx s hs) he (hs.2.le.trans ht.2)))

theorem level_path (h : LevelControl S.L S.b) (hq : q ∈ Good S.L S.b.region)
    (v : H) : ∃ x, ∀ T : ℝ, 0 ≤ T → Weak S q v T x := by
  have hall : ∀ T : ℝ, 0 ≤ T → ∃ x, Weak S q v T x := fun _ => level_horizon h hq v
  simp_rw [weak_iff] at hall ⊢
  exact assemble_path (field_lip S) hall

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.pressure_excludes
#print axioms Kasumi.FreeBoundary.Medium.Tail.level_horizon
#print axioms Kasumi.FreeBoundary.Medium.Tail.level_path
