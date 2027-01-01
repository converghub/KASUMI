import shear_data

/-! Uniform stability of the transverse traveling waves under perturbation
of the pulse. Only one term of the outgoing water amplitude can be active
at each point. No regularity of the approximating pulse is needed here. -/
noncomputable section
namespace Kasumi.Antiplane
open Set

structure Close (f g : ℝ → ℝ) (e : ℝ) : Prop where
  support₁ : Localized f
  support₂ : Localized g
  unit₁ : ∀ x, f x ∈ Icc 0 1
  unit₂ : ∀ x, g x ∈ Icc 0 1
  diff : ∀ x, |f x-g x| ≤ e

theorem outgoing_diff {p t X e : ℝ} {f g : ℝ → ℝ} (hp : p ∈ Ioo 1 1.3)
    (hf : Localized f) (hg : Localized g) (hd : ∀ x, |f x-g x| ≤ e) :
    |B p f t X-B p g t X| ≤ e := by
  unfold B
  rcases le_total (t+4*X) 0 with h|h
  · simpa only [hf _ (.inl h),hg _ (.inl h),mul_zero,add_zero] using hd (-t-4*X)
  · have h' : -t-4*X ≤ 0 := by linarith
    obtain ⟨hl,hu⟩ := (trans_range hp).2.1
    rw [hf _ (.inl h'),hg _ (.inl h'),zero_add,zero_add,← mul_sub,abs_mul,abs_of_pos hl]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.le).trans (hd _)

theorem wave_diff {p e t : ℝ} {f g : ℝ → ℝ} (hp : p ∈ Ioo 1 1.3)
    (hf : Localized f) (hg : Localized g) (hd : ∀ x, |f x-g x| ≤ e)
    (ht : t ∈ Icc 0 1) (X : ℝ) :
    |vf p f t X-vf p g t X| ≤ 2*e ∧ |tf p f t X-tf p g t X| ≤ 2*e ∧
    |vs p f t X-vs p g t X| ≤ e ∧ |ts p f t X-ts p g t X| ≤ 2*e ∧
    |(vf p f t 0-vs p f t 0)-(vf p g t 0-vs p g t 0)| ≤ 2*e := by
  have hh := (decay_range ht).1
  have h₀ : 0 < decay t := by linarith only [hh.1]
  obtain ⟨hl,hu⟩ := (trans_range hp).1
  have ha : |A f t X-A g t X| ≤ e := hd _
  have hb := outgoing_diff (X := X) (t := t) hp hf hg hd
  have hs : |vs p f t X-vs p g t X| ≤ e := by
    unfold vs
    rw [← mul_sub,abs_mul,abs_of_pos (mul_pos h₀ hl)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (show decay t*trans p ≤ 1 from
      (mul_le_of_le_one_left hl.le hh.2).trans (by linarith only [hu]))).trans (hd _)
  refine ⟨?_,?_,hs,?_,?_⟩
  · unfold vf
    rw [← mul_sub,abs_mul,abs_of_pos h₀,add_sub_add_comm]
    refine (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans ?_
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  · unfold tf
    rw [← mul_sub,abs_mul,abs_of_pos h₀,sub_sub_sub_comm]
    refine (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans ?_
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add hb ha)
  · unfold ts
    rw [← mul_sub,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  · have hneg : -t ≤ 0 := neg_nonpos.mpr ht.1
    have he : (vf p f t 0-vs p f t 0)-(vf p g t 0-vs p g t 0) =
        decay t * ((2-3*trans p)*(f t-g t)) := by
      simp only [vf,vs,A,B,mul_zero,sub_zero,add_zero,hf _ (.inl hneg),hg _ (.inl hneg),refl]
      ring
    rw [he,abs_mul,abs_of_pos h₀,abs_mul,abs_of_pos (by linarith only [hu] : 0 < 2-3*trans p)]
    refine (mul_le_of_le_one_left (mul_nonneg (by linarith only [hu]) (abs_nonneg _)) hh.2).trans ?_
    exact mul_le_mul (by linarith only [hl]) (hd _) (abs_nonneg _) (by norm_num)

theorem fields {p e t : ℝ} {f g : ℝ → ℝ} (hp : p ∈ Ioo 1 1.3) (hc : Close f g e)
    (ht : t ∈ Icc 0 1) (X : ℝ) :
    |vf p f t X-vf p g t X| ≤ 2*e ∧ |tf p f t X-tf p g t X| ≤ 2*e ∧
    |vs p f t X-vs p g t X| ≤ e ∧ |ts p f t X-ts p g t X| ≤ 2*e := by
  obtain ⟨a,b,c,d,_⟩ := wave_diff hp hc.support₁ hc.support₂ hc.diff ht X
  exact ⟨a,b,c,d⟩

theorem wave_unit {p t : ℝ} {f : ℝ → ℝ} (hp : p ∈ Ioo 1 1.3) (hf : Localized f)
    (hu : ∀ x, f x ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (X : ℝ) :
    |vf p f t X| ≤ 2 ∧ |tf p f t X| ≤ 2 ∧ |vs p f t X| ≤ 1 ∧
    |ts p f t X| ≤ 2 ∧ |vf p f t 0-vs p f t 0| ≤ 2 := by
  have hh : ∀ x, |f x-0| ≤ 1 := by
    intro x
    rw [sub_zero,abs_of_nonneg (hu x).1]
    exact (hu x).2
  simpa [vf,tf,vs,ts,A,B] using wave_diff hp hf (g := fun _ => 0) (fun _ _ => rfl) hh ht X

theorem rate_difference {a b m M k d : ℝ} (ha : |a| ≤ k) (hb : |b| ≤ k)
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : |a-b| ≤ d) :
    |m*a^2-m*b^2| ≤ M*(d*(k+k)) := by
  rw [← mul_sub,sq_sub_sq,abs_mul,abs_of_nonneg hm,abs_mul,mul_comm |a+b|]
  exact mul_le_mul hM (mul_le_mul hd ((abs_add_le a b).trans (add_le_add ha hb))
    (abs_nonneg _) ((abs_nonneg _).trans hd)) (by positivity) (hm.trans hM)

theorem rates {p e t : ℝ} {f g : ℝ → ℝ} (hp : p ∈ Ioo 1 1.3) (hc : Close f g e)
    (ht : t ∈ Icc 0 1) (X : ℝ) :
    |drag 4 t (vf p f t X) - drag 4 t (vf p g t X)| ≤ 32*e ∧
    |relax (1/4) t (tf p f t X) - relax (1/4) t (tf p g t X)| ≤ 32*e ∧
    |drag 2 t (vs p f t X) - drag 2 t (vs p g t X)| ≤ 4*e ∧
    |relax 2 t (ts p f t X) - relax 2 t (ts p g t X)| ≤ 4*e ∧
    |slip p (vf p f t 0) (vs p f t 0) - slip p (vf p g t 0) (vs p g t 0)| ≤ 12*e := by
  obtain ⟨a,b,c,d,k⟩ := wave_diff hp hc.support₁ hc.support₂ hc.diff ht X
  obtain ⟨a₁,b₁,c₁,d₁,k₁⟩ := wave_unit hp hc.support₁ hc.unit₁ ht X
  obtain ⟨a₂,b₂,c₂,d₂,k₂⟩ := wave_unit hp hc.support₂ hc.unit₂ ht X
  obtain ⟨hl,hu⟩ := (decay_range ht).2.1
  have hn : 0 < damping t := by linarith only [hl]
  refine ⟨?_,?_,?_,?_,?_⟩
  · convert rate_difference a₁ a₂ (m := damping t*4) (M := 4) (by positivity)
      (by linarith only [hu]) a using 1
    ring
  · have h (v : ℝ) : relax (1/4) t v = damping t * 4 * v^2 := by unfold relax; ring
    rw [h,h]
    convert rate_difference b₁ b₂ (m := damping t*4) (M := 4) (by positivity)
      (by linarith only [hu]) b using 1
    ring
  · convert rate_difference c₁ c₂ (m := damping t*2) (M := 2) (by positivity)
      (by linarith only [hu]) c using 1
    ring
  · have h (v : ℝ) : relax 2 t v = damping t / 2 * v^2 := by unfold relax; ring
    rw [h,h]
    convert rate_difference d₁ d₂ (m := damping t/2) (M := 1/2) (by positivity)
      (by linarith only [hu]) d using 1
    ring
  · convert rate_difference k₁ k₂ (m := p) (M := 1.5) (by linarith only [hp.1])
      (by linarith only [hp.2]) k using 1
    ring

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.outgoing_diff
#print axioms Kasumi.Antiplane.wave_diff
#print axioms Kasumi.Antiplane.fields
#print axioms Kasumi.Antiplane.wave_unit
#print axioms Kasumi.Antiplane.rate_difference
#print axioms Kasumi.Antiplane.rates
