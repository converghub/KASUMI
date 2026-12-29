import FreeMain

/-! Long lead times. A permanent zero mode is useful for proving a
limit lower bound. A small common shift then removes this mode while
preserving every exact matching observation and almost the entire gap
through any prescribed finite end time. -/
noncomputable section
namespace Kasumi.Thermal.Free
open PhaseAffine Finset Filter Topology

variable {J I : Type*} [Fintype J] [Fintype I] {r B : ℝ}

def jump (l : ℝ) : ℝ := if l = 0 then 0 else 1

theorem late_mode {l : ℝ} (hl : 0 ≤ l) :
    Tendsto (response l) atTop (𝓝 (jump l)) := by
  change Tendsto (fun t => response l t) _ _
  rcases hl.eq_or_lt with hl | hl
  · simp [← hl,response,jump,tendsto_const_nhds]
  have hn : -2*l < 0 := mul_neg_of_neg_of_pos (by norm_num) hl
  have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hn)
  simpa [Function.comp_def,response,jump,hl.ne'] using
    (tendsto_const_nhds (x:=(1:ℝ))).sub he

theorem late_signal {L : I → ℝ} (hL : ∀ i, 0 ≤ L i) (p : I → ℝ) :
    Tendsto (signal L p) atTop (𝓝 (dot p (jump ∘ L))) := by
  exact tendsto_finset_sum (f:=fun i t => p i * response (L i) t) univ
    (fun i _ => tendsto_const_nhds.mul (late_mode (hL i)))

/-- No finite list of continuous readings can approximate the jump
uniformly below one half. Use at most m+2 rates to refute any such claim. -/
theorem slow_modes (t : J → ℝ) (hB : 0 < B) (hr : 0 ≤ r) (hr' : r < 1/2) :
    ∃ L p q : Budget J → ℝ, (∀ i, L i ∈ Set.Icc 0 B) ∧ Prob p ∧ Prob q ∧
      (∀ j, signal L p (t j) = signal L q (t j)) ∧
      2*r < |dot p (jump ∘ L) - dot q (jump ∘ L)| := by
  let L := fun x : ℝ => max 0 (min B x)
  let A := fun j x => response (L x) (t j)
  have h0 : L 0 = 0 := by simp [L,hB.le]
  have hn : ¬ Dual A 0 (jump ∘ L) r := by
    rintro ⟨a,b,h⟩
    let F := fun x => a + ∑ j, b j * A j x
    have hF : Continuous F := by unfold F A L response; fun_prop
    have h₀ : |0 - F 0| ≤ r := by simpa [jump,h0,F] using h 0
    have hc : IsClosed {x | |1-F x| ≤ r} := isClosed_le (by fun_prop) continuous_const
    have hs : Set.Ioi (0:ℝ) ⊆ {x | |1-F x| ≤ r} := by
      intro x hx
      have hl : 0 < L x := lt_of_lt_of_le (lt_min hB hx) (le_max_right _ _)
      simpa [Set.mem_setOf_eq,F,jump,hl.ne'] using h x
    have he := closure_minimal hs hc
    rw [closure_Ioi] at he
    have h₁ : |1-F 0| ≤ r := he (Set.left_mem_Ici)
    linarith [(abs_le.mp h₀).1,(abs_le.mp h₁).2]
  obtain ⟨z,p,q,hp,hq,he,hd⟩ := obstruction (fun _ => le_rfl) hr hn
  refine ⟨L ∘ z,p,q,fun i => ⟨le_max_left _ _,max_le hB.le (min_le_left _ _)⟩,
    hp,hq,fun j => ?_,hd⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [Pi.zero_apply,mul_zero] using he j))

theorem shift_heat {p : I → ℝ} (hp : Prob p) (L : I → ℝ) (d t : ℝ) :
    signal (fun i => L i+d) p t = 1 - Real.exp (-2*d*t) * (1-signal L p t) := by
  have hx (i) : Real.exp (-2*(L i+d)*t) = Real.exp (-2*d*t) * Real.exp (-2*L i*t) := by
    rw [←Real.exp_add]
    congr 1
    ring
  simp only [signal,dot,response,hx,mul_sub,mul_one,sum_sub_distrib,hp.2,
    sub_sub_cancel,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- A single pair works across the whole window. Its rates are strictly
positive and strictly below any supplied cap. The start is chosen
before the end, and the end before the pair. -/
theorem window (t : J → ℝ) (hB : 0 < B) (hr : 0 ≤ r) (hr' : r < 1/2) :
    ∃ S : ℝ, 0 < S ∧ ∀ H : ℝ, S ≤ H →
      ∃ L p q : Budget J → ℝ, (∀ i, L i ∈ Set.Ioo 0 B) ∧ Prob p ∧ Prob q ∧
        (∀ j, signal L p (t j) = signal L q (t j)) ∧
        ∀ T ∈ Set.Icc S H, 2*r < |signal L p T - signal L q T| := by
  have hb : 0 < B/2 := half_pos hB
  obtain ⟨s,hs,hs'⟩ := exists_between hr'
  obtain ⟨L,p,q,hl,hp,hq,he,hd⟩ := slow_modes t hb (hr.trans hs.le) hs'
  have hL := fun i => (hl i).1
  have hlim := ((late_signal hL p).sub (late_signal hL q)).abs
  obtain ⟨S,hS⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    (hlim.eventually_const_lt hd))
  refine ⟨S,(hS S le_rfl).1,fun H _ => ?_⟩
  let W := fun d => Real.exp (-2*d*H) * (2*s)
  have hw : Continuous W := by unfold W; fun_prop
  have hw' : 2*r < W 0 := by simp [W,hs]
  have hu : ∀ᶠ d in 𝓝 (0:ℝ), 2*r < W d ∧ d < B/2 :=
    (continuousAt_const.eventually_lt hw.continuousAt hw').and (gt_mem_nhds hb)
  obtain ⟨d,⟨h₁,h₂⟩,hd'⟩ := ((hu.filter_mono (nhdsWithin_le_nhds
    (s:=Set.Ioi (0:ℝ)))).and self_mem_nhdsWithin).exists
  change 0 < d at hd'
  refine ⟨fun i => L i + d,p,q,fun i => ⟨add_pos_of_nonneg_of_pos (hL i) hd',
    by change L i + d < B; linarith only [(hl i).2,h₂]⟩,hp,hq,fun j => ?_,fun T ht => ?_⟩
  · rw [shift_heat hp,shift_heat hq,he]
  rw [shift_heat hp,shift_heat hq,sub_sub_sub_cancel_left,← mul_sub,
    sub_sub_sub_cancel_left,abs_mul,abs_of_pos (Real.exp_pos _)]
  have hem : Real.exp (-2*d*H) ≤ Real.exp (-2*d*T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 (by linarith))
  exact h₁.trans_le (mul_le_mul hem (hS T ht.1).2.le (by linarith) (Real.exp_pos _).le)

end Kasumi.Thermal.Free
#print axioms Kasumi.Thermal.Free.late_mode
#print axioms Kasumi.Thermal.Free.late_signal
#print axioms Kasumi.Thermal.Free.slow_modes
#print axioms Kasumi.Thermal.Free.shift_heat
#print axioms Kasumi.Thermal.Free.window
