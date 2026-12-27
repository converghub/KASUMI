import MomentHomothety

noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

open intervalIntegral
theorem average {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a.lo a.hi)) (hg : Continuous g)
    (hn : ∀ s, 0≤g s) :
    ∃ z, Admits a z ∧ (∫ s in a.lo..a.hi, f s*g s)=f z*(∫ s in a.lo..a.hi, g s) := by
  obtain ⟨x,hx,h₁⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr a.valid) hf
  obtain ⟨y,hy,h₂⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr a.valid) hf
  have h := isPreconnected_Icc.intermediate_value hx hy
    (hf.mul (continuousOn_const (c:=(∫ s in a.lo..a.hi, g s))))
  have ht := (hf.mul hg.continuousOn).intervalIntegrable_of_Icc (μ:=MeasureTheory.volume) a.valid
  have hg' (c : ℝ) := (hg.intervalIntegrable (μ:=MeasureTheory.volume) a.lo a.hi).const_mul c
  have he : (∫ s in a.lo..a.hi, f s*g s) ∈
      Icc (f x*(∫ s in a.lo..a.hi, g s)) (f y*(∫ s in a.lo..a.hi, g s)) := by
    rw [←integral_const_mul,←integral_const_mul]
    exact ⟨integral_mono_on a.valid (hg' _) ht
      (fun z hz => mul_le_mul_of_nonneg_right (h₁ hz) (hn z)),
      integral_mono_on a.valid ht (hg' _) (fun z hz => mul_le_mul_of_nonneg_right (h₂ hz) (hn z))⟩
  obtain ⟨z,hz,hf'⟩ := h he
  exact ⟨z,hz,hf'.symm⟩

variable {c : Range}
theorem two_widths (h : Smooth a (N+1) D) (hn : 2≤N) (hb : b.lo<b.hi)
    (hl : b.lo=a.lo) (hh : b.hi≤a.hi) (hl' : c.lo=b.lo) (hh' : c.hi≤b.hi) :
    ∃ z, Admits a z ∧ extremum b N D-extremum c N D=
      (amplitude b N-amplitude c N)*D N z := by
  let s := (c.hi-b.lo)/(b.hi-b.lo)
  have ht : 0<b.hi-b.lo := sub_pos.mpr hb
  have hs : 0≤s := div_nonneg (sub_nonneg.mpr (hl'.ge.trans c.valid)) ht.le
  have hs' : s≤1 := (div_le_one ht).mpr (sub_le_sub_right hh' _)
  apply homothety h hn hb hl.ge hh (hl'.trans hl).ge (hh'.trans hh)
    (.inl rfl) hs hs'
  · simp [affine,hl']
  rw [affine,show s=(c.hi-b.lo)/(b.hi-b.lo) from rfl,div_mul_cancel₀ _ ht.ne']
  ring

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.average
#print axioms Kasumi.Buried.Moment.two_widths
