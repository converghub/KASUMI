import medium_natural

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Twice the irreversible heat fits inside the work relative to
the incident velocity. No sign restriction on that velocity. -/
theorem receiver_loss (r : ℝ) : 2 * Reaction.heat r ≤ Reaction.push r * r := by
  rcases le_total r 0 with h|h
  · obtain ⟨hp,hq,_⟩ := Sweep.no_compression h
    simp [hp,hq]
  have hn := mul_nonneg (Reaction.push_nonneg r) h
  rw [Reaction.heat,max_eq_left h,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hn]

theorem receiver_work (U w : ℝ) :
    Sweep.supply U w + Reaction.heat (U-w) ≤ Sweep.reversible (U-w) + Reaction.push (U-w)*U := by
  linarith only [receiver_loss (U-w),Sweep.power_split U w]

variable [CompleteSpace H] {S : System H} {q v : H} {T t : ℝ} {x : ℝ → State H}

def movingEnergy (S : System H) (w : H) (y : State H) :=
  ordinary S.L S.b (y.2.1 - w) (y.2.1 - w) / 2 + stored S.L S.b y.1

/-- A free direction that carries the incident speed gives a time-independent
budget, even though the supplied power need not have a known time integral. -/
theorem moving_bound (w : H)
    (hf : ∀ a ∈ Good S.L S.b.region, work S.L S.b a w = 0)
    (hw : ∀ u z, S.inlet.input u + S.inlet.shock u ≤
      S.inlet.rev u + ⟪applied S u z,w⟫)
    (hx : OrdinaryMotion S q v T x) (ht : t ∈ Icc 0 T) :
    movingEnergy S w (x t) + heat (x t).2.2 + (x t).2.2.2.1 ≤
      movingEnergy S w (start q v) := by
  let G := ordinary S.L S.b
  let F := fun s => (x s).2.2.2.2.2 + (x s).2.2.2.1 - (x s).2.2.2.2.1 - G w (x s).2.1
  have hc : F t ≤ F 0 + t*0 := by
    apply cap_path ht.1
    intro s hs
    obtain ⟨hg,_,⟨a,ha,he⟩,hz⟩ := hx.2 s ⟨hs.1,hs.2.trans ht.2⟩
    have hd := second_rate (second_rate hz)
    have hu := (G w).hasFDerivAt.comp_hasDerivAt s ha
    refine ⟨_,(((second_rate hd).add (first_rate (second_rate hz))).sub
      (first_rate hd)).sub hu,?_⟩
    change S.inlet.input (x s).2.1 + S.inlet.shock (x s).2.1 -
      S.inlet.rev (x s).2.1 - ordinary S.L S.b w a ≤ 0
    rw [ordinary_swap]
    have hi := he w
    rw [hf _ hg,add_zero] at hi
    linarith only [hi,hw (x s).2.1 (x s).2.2]
  simp only [F,G,hx.1,start,Prod.snd_zero,Prod.fst_zero,mul_zero] at hc
  have hi := test_conserved (ordinary_rate S.L S.b) hx ht
  simp only [testInvariant,testEnergy,start] at hi
  simp only [movingEnergy,start,map_sub,ContinuousLinearMap.sub_apply,
    ordinary_swap S.L S.b v w,ordinary_swap S.L S.b (x t).2.1 w]
  linarith only [hi,hc]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.receiver_loss
#print axioms Kasumi.FreeBoundary.Medium.receiver_work
#print axioms Kasumi.FreeBoundary.Medium.moving_bound
