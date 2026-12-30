import ImpactFluxForwardCheck

/-! Two one-sided evaluations suffice for inverse verification. The search strategy is irrelevant. Both Mach bounds are checked without computing a square root. -/
namespace Kasumi.Impact.CubicFlux.Certificate
open Set

variable {α w t q : ℚ} {n : ℕ}


structure Window where
  l : ℚ
  r : ℚ
  wL : ℚ
  wU : ℚ
  NL : ℚ
  NU : ℚ
  leftTerms : ℕ
  rightTerms : ℕ

def bounds (s : Source) (q : ℚ) (f : Window) := decide (
  0 < f.l ∧ f.l < 1 ∧ 0 < f.r ∧ f.r < 1 ∧ f.wL ≤ f.l ∧ f.r ≤ f.wU ∧
  0 < f.NL ∧ 0 < f.NU ∧ 1-1/f.NL^2 ≤ f.l ∧ f.r ≤ 1-1/f.NU^2 ∧
  score (hi (parameter s) f.l f.leftTerms) (q/s.B) ≤ 0 ∧
  0 ≤ score (lo (parameter s) f.r f.rightTerms) (q/s.B))

def covers (f : Window) (N : ℝ) :=
  strength N ∈ Icc (f.wL:ℝ) f.wU ∧ N ∈ Icc (f.NL:ℝ) f.NU

theorem strength_order {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : strength u ≤ strength v) : u ≤ v := by
  rw [strength,strength,sub_le_sub_iff_left] at h
  have he := (one_div_le_one_div (sq_pos_of_pos hv) (sq_pos_of_pos hu)).mp h
  nlinarith

theorem value_order {a u v : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) (h : value a u ≤ value a v) : u ≤ v := by
  apply ((closed_strict ha).le_iff_le (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv)).mp
  simpa only [closed,if_neg hu.1.ne',if_neg hv.1.ne'] using h

theorem inverse_cover {s : Source} {f : Window} (hs : checked s) (hf : bounds s q f)
    {N : ℝ} (hn : 1 < N) (he : (s.B:ℝ)*value (parameter s) (strength N) = q) :
    covers f N := by
  rw [bounds,decide_eq_true_eq] at hf
  obtain ⟨hl,hl',hr,hr',hw,hw',hL,hR,h₁,h₂,hlo,hhi⟩ := hf
  have h₃ : f.l ∈ Ioo (0:ℚ) 1 := ⟨hl,hl'⟩
  have h₄ : f.r ∈ Ioo (0:ℚ) 1 := ⟨hr,hr'⟩
  have ha := parameter_mem hs
  have hu := (certified (cast_unit ha) f.leftTerms (cast_unit h₃)).2.trans
    ((upper_iff (score_pair ha h₃ _).2).mp hlo)
  have hv := ((lower_iff (score_pair ha h₄ _).1).mp hhi).trans
    (certified (cast_unit ha) f.rightTerms (cast_unit h₄)).1
  have hd : ((q / s.B:ℚ):ℝ) = value (parameter s) (strength N) := by
    rw [Rat.cast_div,← he,mul_div_cancel_left₀ _ (calibration hs).2.2.1.ne']
  rw [hd] at hu hv
  have h₅ := value_order (cast_unit ha) (cast_unit h₃) (strength_mem hn) hu
  have h₆ := value_order (cast_unit ha) (strength_mem hn) (cast_unit h₄) hv
  have hp := zero_lt_one.trans hn
  exact ⟨⟨le_trans (by exact_mod_cast hw) h₅,h₆.trans (by exact_mod_cast hw')⟩,
    strength_order (by exact_mod_cast hL) hp (le_trans (by unfold strength; exact_mod_cast h₁) h₅),
    strength_order hp (by exact_mod_cast hR) (h₆.trans (by unfold strength; exact_mod_cast h₂))⟩

end Kasumi.Impact.CubicFlux.Certificate
#print axioms Kasumi.Impact.CubicFlux.Certificate.strength_order
#print axioms Kasumi.Impact.CubicFlux.Certificate.value_order
#print axioms Kasumi.Impact.CubicFlux.Certificate.inverse_cover
