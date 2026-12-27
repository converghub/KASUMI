import BoxEdge

/-! For any nondegenerate fixed pressure range, every smaller multiplicative factor fails at equal sensor widths as small as desired, with just two pressures. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

variable {l v : ℝ}


variable (H : Range P a b) (hi : inside l v P) (hl : 1<l) (hv : l≤v)

variable (A : Wedge l v t d)

open Filter Topology

theorem continuous_imbalance (hl : 1<l) (hv : l<v) :
    ContinuousAt (imbalance l v) 0 := by
  have h (x : ℝ) (hx : 1<x) : ContinuousAt slope x := by
    have hh : x+3≠0 := by linarith only [hx]
    unfold slope
    exact continuousAt_const.sub (continuousAt_const.div
      ((continuousAt_id.add continuousAt_const).pow 2) (pow_ne_zero _ hh))
  have h₀ : ContinuousAt slope (v-0) := by rw [sub_zero];exact h _ (hl.trans hv)
  have h₁ : ContinuousAt slope (l+0) := by rw [add_zero];exact h _ hl
  exact (h₀.comp (continuousAt_const.sub continuousAt_id)).sub
    (h₁.comp (continuousAt_const.add continuousAt_id))

theorem perturb (hl : 1<l) (hv : l<v) (hc : c<Ratio l v) (hw : 0<w) :
    ∃ t, 0<t ∧ t<w ∧ l+t≤v-t ∧
      (c<1 ∨ 3*c*fraction l v/2<fraction l v+imbalance l v t) := by
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), c<1 ∨ 3*c*fraction l v/2<fraction l v+imbalance l v t := by
    rcases lt_max_iff.mp hc with hh|hh
    · exact Eventually.of_forall fun _ => Or.inl hh
    have hp := (tune hl hv).1
    have hi := mul_lt_mul_of_pos_right hh hp
    have hv' : 3*c*fraction l v/2<fraction l v+imbalance l v 0 := by
      rw [imbalance,sub_zero,add_zero,←(tune hl hv).2.2]
      linarith only [hi]
    have he := (continuousAt_const.eventually_lt
      (continuousAt_const.add (continuous_imbalance hl hv)) hv')
    exact he.mono fun _ h => Or.inr h
  have h₁ : ∀ᶠ t in 𝓝 (0:ℝ), t<w := Iio_mem_nhds hw
  have h₂ : ∀ᶠ t in 𝓝 (0:ℝ), t<(v-l)/2 := Iio_mem_nhds (by linarith only [hv])
  obtain ⟨t,hp,hh,hu,he⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually
    (h₁.and (h₂.and ht))).exists
  exact ⟨t,hp,hh,by linarith only [hu],he⟩

theorem sharp (hl : 1<l) (hv : l<v) (hc : c<Ratio l v) (hw : 0<w) :
    ∃ t d, t<w ∧ Wedge l v t d ∧ free (cap l v t d)=d/2 ∧
    c*free (cap l v t d)<coherent 1 (cap l v t d) := by
  obtain ⟨t,hp,hh,hu,he⟩ := perturb hl hv hc hw
  obtain ⟨hf,h₁,h₂⟩ := tune hl hv
  let d := fraction l v*t
  have hA : Wedge l v t d := ⟨hl,hu,mul_pos hf hp,mul_le_of_le_one_left hp.le h₁.le⟩
  have hx := marginal hA (by rw [←h₂,mul_assoc])
  refine ⟨t,d,hh,hA,hx,?_⟩
  rcases he with he|he
  · have hd : 0<free (cap l v t d) := hx.symm ▸ half_pos hA.width
    exact (mul_lt_of_lt_one_left hd he).trans_le (price_one (family hA)).1
  rw [hx]
  have hm := penalty hA
  have hs := mul_lt_mul_of_pos_right he hp
  unfold d at hm ⊢
  linarith only [hm,hs]

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.continuous_imbalance
#print axioms Kasumi.PressureBox.perturb
#print axioms Kasumi.PressureBox.sharp
