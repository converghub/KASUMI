import medium_gc_system

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open Global
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Near a zero the fraction of material with small determinant can
decay linearly, even if the zero set itself has zero mass. -/
def ThickLevels (b : Body) (J : Vec → ℝ) :=
  ∃ d > (0:ℝ), ∀ s > (0:ℝ), ∃ r ∈ Ioc (0:ℝ) s, d*r ≤ b.vol.real {x | J x ≤ r}

theorem pile (b : Body) {J : Vec → ℝ} (hc : Continuous J)
    {d : ℝ} (hd : ∀ s > (0:ℝ), ∃ r ∈ Ioc (0:ℝ) s, d*r ≤ b.vol.real {x | J x ≤ r})
    (n : ℕ) :
    ∃ g : Vec → ℝ, Integrable g b.vol ∧ (↑n:ℝ)*d ≤ ∫ x, g x ∂b.vol ∧
      (∃ L : ℝ, ∀ x, 0 ≤ g x ∧ g x ≤ L) ∧
      ∃ δ > (0:ℝ), ∀ x, g x * (J x + δ) ≤ 4 := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0,integrable_zero _ _ _,by simp,⟨0,fun _ => ⟨le_rfl,le_rfl⟩⟩,
      ⟨1,one_pos,fun _ => by norm_num⟩⟩
  | succ n ih =>
    obtain ⟨g,hg,hn,⟨L,hL⟩,δ,hδ,hx⟩ := ih
    have hl := (hL 0).1.trans (hL 0).2
    obtain ⟨r,⟨hr,hr'⟩,hm⟩ := hd (min δ (1/(L+1))) (by positivity)
    obtain ⟨hδ',hb⟩ := le_min_iff.mp hr'
    have hL' : L ≤ 1/r := (le_add_of_nonneg_right zero_le_one).trans
      ((le_div_iff₀ hr).mpr (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hb))
    let A := {x | J x ≤ r}
    have ha : MeasurableSet A := isClosed_le hc continuous_const |>.measurableSet
    let f := A.indicator (fun _ => 1/r)
    have hf : Integrable f b.vol := (integrable_const _).indicator ha
    refine ⟨fun x => g x + f x,hg.add hf,?_,⟨L+1/r,fun x => ?_⟩,r,hr,fun x => ?_⟩
    · rw [integral_add hg hf,Nat.cast_succ,add_mul,one_mul]
      apply add_le_add hn
      rw [show f = A.indicator (fun _ => 1/r) from rfl,integral_indicator ha,
        setIntegral_const,smul_eq_mul,← mul_div_assoc,mul_one]
      exact (le_div_iff₀ hr).mpr hm
    · have h : 0 ≤ f x ∧ f x ≤ 1/r := by
        by_cases a : x ∈ A <;> simp [f,a,hr.le]
      exact ⟨add_nonneg (hL x).1 h.1,add_le_add (hL x).2 h.2⟩
    · change (g x + f x) * (J x + r) ≤ 4
      by_cases a : x ∈ A
      · have hv : J x ≤ r := a
        rw [show f x = 1/r from Set.indicator_of_mem a _]
        calc
          _ ≤ (g x + 1/r) * (r+r) := mul_le_mul_of_nonneg_left
              (add_le_add_right hv _) (add_nonneg (hL x).1 (by positivity))
          _ ≤ (1/r+1/r) * (r+r) := mul_le_mul_of_nonneg_right
              (add_le_add ((hL x).2.trans hL') le_rfl) (by positivity)
          _ = 4 := by field_simp; ring
      · rw [show f x = 0 from Set.indicator_of_not_mem a _,add_zero]
        exact (mul_le_mul_of_nonneg_left (add_le_add_left hδ' _) (hL x).1).trans (hx x)

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.pile
