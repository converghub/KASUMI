import BoxEstimator

/-! Pressure-range slope limits on cumulative irreversible heat, with no dependence on the number of cells or the jump width. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

variable {l v : ℝ} {H : Range P a b}

def inside (l v : ℝ) (P : List (Span ℝ)) := ∀ I∈P, l≤I.lo ∧ I.hi≤v
def occupies (l v : ℝ) (X : List ℝ) := ∀ x∈X, x∈Icc l v
def Speed (l v : ℝ) := min (slope v) (1-slope l)
def Ratio (l v : ℝ) := max 1 (2*(1+Speed l v)/3)

theorem occupy (he : inside l v P) (h : FitsRow P X) : occupies l v X := by
  unfold FitsRow at h
  induction h with
  | nil => simp [occupies]
  | @cons I x P X hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · have hv := he _ List.mem_cons_self
      exact ⟨hv.1.trans hx.1,hx.2.trans hv.2⟩
    exact ih (fun _ hu => he _ (List.mem_cons_of_mem _ hu)) y hy

theorem strict_slope (hx : 1<x) : 0<slope x ∧ slope x<1 := by
  have hl : 4<x+3 := by linarith only [hx]
  have hh : 16<(x+3)^2 := by nlinarith only [hl]
  have hp : 0<(x+3)^2 := by linarith only [hh]
  rw [slope]
  exact ⟨sub_pos.mpr ((div_lt_one hp).mpr hh),sub_lt_self _ (by positivity)⟩

theorem slope_mono (hx : 1<x) (hy : x<y) : slope x<slope y := by
  have hh : 0<x+3 := by linarith only [hx]
  have he : (x+3)^2<(y+3)^2 := by nlinarith only [hh,hy]
  exact sub_lt_sub_left (div_lt_div_of_pos_left (by norm_num) (by positivity) he) _

theorem slope_guard (hl : 1<l) (hx : l≤x) (h : x≤y) (hy : y≤v) :
    slope l*(y-x)≤heat y-heat x ∧ heat y-heat x≤slope v*(y-x) := by
  have hx' := hl.trans_le hx
  have hy' := hx'.trans_le h
  have h₁ := convex_heat.support _ hx' _ hy'
  have h₂ := convex_heat.support _ hy' _ hx'
  have h₃ := convex_heat.increasing _ hl _ hx
  have h₄ := convex_heat.increasing _ hy' _ hy
  exact ⟨(mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr h)).trans h₁,
    (show heat y-heat x≤slope y*(y-x) by linarith only [h₂]).trans
      (mul_le_mul_of_nonneg_right h₄ (sub_nonneg.mpr h))⟩

theorem gradient (hl : 1<l) (hx : occupies l v X) (hy : occupies l v Y) (h : List.Forall₂ (·≤·) X Y) :
    slope l*(Y.sum-X.sum)≤total heat Y-total heat X ∧
    total heat Y-total heat X≤slope v*(Y.sum-X.sum) := by
  induction h with
  | nil => simp [total]
  | cons he _ ih =>
    have h₁ := slope_guard hl (hx _ List.mem_cons_self).1 he (hy _ List.mem_cons_self).2
    have h₂ := ih (fun _ hu => hx _ (List.mem_cons_of_mem _ hu))
      (fun _ hu => hy _ (List.mem_cons_of_mem _ hu))
    rw [List.sum_cons,List.sum_cons,total_cons,total_cons]
    exact ⟨by linarith only [h₁.1,h₂.1],by linarith only [h₁.2,h₂.2]⟩

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.occupy
#print axioms Kasumi.PressureBox.strict_slope
#print axioms Kasumi.PressureBox.slope_mono
#print axioms Kasumi.PressureBox.slope_guard
#print axioms Kasumi.PressureBox.gradient
