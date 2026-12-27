import WindowCubic

/-! Put any permitted pressure vector into the three ordered branches. -/
namespace Kasumi.Window
open RawRank Buried Buried.Hermite PressureScan Condition Condition.RealCenter Fiber
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {A : Train pairRange} {w k : ℚ} {p q r x y z c u K : ℝ}

theorem in_order (ha : Fixed D g y₀ α A) :
    ∃ x y z : ℝ, List.Perm [5+x,5+y,5+z] A.points ∧
      x∈Set.Icc (-2:ℝ) (-1) ∧ y∈Set.Icc (-1:ℝ) 1 ∧ z∈Set.Icc (1:ℝ) 2 ∧
      deviation A=x^3-3*x ∧ deviation A=z^3-3*z := by
  obtain ⟨p,q,r,he,h₁,h₂,h₃⟩ := centered_cubic D g y₀ α ha
  obtain ⟨U,hp,hs⟩ := perm_sorted [p,q,r]
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp hp.length_eq
  have hx := hp.sum_eq
  have hy := (hp.map (fun u => u^2)).sum_eq
  have hz := hp.prod_eq
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,←add_assoc,
    List.prod_cons,List.prod_nil,mul_one,←mul_assoc] at hx hy hz
  simp at hs
  obtain ⟨b₁,b₂,b₃,hx',hz'⟩ := branch_bounds (hx.trans h₁) (hy.trans h₂) hs.1.1 hs.2
  refine ⟨x,y,z,?_,b₁,b₂,b₃,?_,?_⟩
  · rw [he];exact hp.map (fun u => 5+u)
  · rw [h₃,← hz,hx']
  rw [h₃,← hz,hz']

theorem increasing : StrictMonoOn (fun u : ℝ => u^3-3*u) (Set.Ici 1) := by
  intro a ha b hb he
  have h₁ : 1≤a*b := one_le_mul_of_one_le_of_one_le ha hb
  have h₂ : 1≤a^2 := one_le_pow₀ ha
  have h₃ : 1<b^2 := one_lt_pow₀ (lt_of_le_of_lt (show 1≤a from ha) he) (by decide)
  have hh : 0<a^2+a*b+b^2-3 := by linarith
  change a^3-3*a < b^3-3*b
  linarith only [mul_pos (sub_pos.mpr he) hh]

theorem left_or_right (hx : x≤-1) (hz : 1≤z) (hw : 1≤u)
    (h₁ : c=x^3-3*x) (h₂ : c=z^3-3*z) :
    -u≤x ∨ z≤u ↔ 3*u-u^3 ≤ |c| := by
  have hl := increasing.le_iff_le (show -x∈Set.Ici (1:ℝ) from by change 1≤-x;linarith) hw
  have hr := increasing.le_iff_le hz hw
  change (-x)^3-3*(-x) ≤ u^3-3*u ↔ -x≤u at hl
  change z^3-3*z ≤ u^3-3*u ↔ z≤u at hr
  rcases le_total c 0 with h|h
  · rw [abs_of_nonpos h]
    constructor
    · rintro (ha|ha)
      · have := hl.mpr (by linarith)
        linarith
      have := hr.mpr ha
      linarith
    intro h'
    exact Or.inr (hr.mp (by linarith))
  rw [abs_of_nonneg h]
  constructor
  · rintro (ha|ha)
    · have := hl.mpr (by linarith)
      linarith
    have := hr.mpr ha
    linarith
  intro h'
  left
  have := hl.mp (by linarith)
  linarith

end Kasumi.Window
#print axioms Kasumi.Window.in_order
#print axioms Kasumi.Window.increasing
#print axioms Kasumi.Window.left_or_right
