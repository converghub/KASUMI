import shear_grid
import shear_gap

/-! Resolution is certified on the full continuum of split states.
In addition to initial sampling we allow bounded errors in each reported
heat, for example from enclosing a root or rounding a scalar. -/
noncomputable section
namespace Kasumi.Antiplane
open Set Kasumi.Release

def radius (N : ℕ) (c : ℝ) := c*(1/(N:ℝ))^4

theorem wider_grid {N : ℕ} (hn : 128 ≤ N) {c : ℝ} (hc : 0 ≤ c) :
    radius N c ≤ radius 128 c := by
  have h : (128 : ℝ) ≤ N := by exact_mod_cast hn
  unfold radius
  push_cast
  gcongr

theorem separated {N : ℕ} (hn : 128 ≤ N) {c x y a b d : ℝ} (hc : 0 ≤ c)
    (hx : |a-x| ≤ radius N c) (hy : |b-y| ≤ radius N c)
    (hd : d < x-y) (hr : 4*radius 128 c < d) :
    b + radius N c < a - radius N c := by
  linarith only [(abs_le.mp hx).1,(abs_le.mp hy).2,hd,hr,wider_grid hn hc]

theorem grid_separates {N : ℕ} (hn : 128 ≤ N) {y : ℝ} (hy : y ∈ Icc 0.6 0.601) :
    let p := contactP direct
    let q := contactP (split y hy)
    let a := wave p (interp N)
    let b := wave q (interp N)
    thinHeat (split y hy) + 0.006 < thinHeat direct ∧
    resistance b 1 + radius N 20 < resistance a 1 - radius N 20 ∧
    fluidHeat a 1 + radius N 16 < fluidHeat b 1 - radius N 16 ∧
    solidHeat a 1 + radius N 4 < solidHeat b 1 - radius N 4 ∧
    friction q b 1 + radius N 12 < friction p a 1 - radius N 12 := by
  have h : 0 < N := by omega
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := five_gaps hy
  obtain ⟨a,b,c,d⟩ := grid_heats (in_range direct) h (t := 1) (by norm_num)
  obtain ⟨e,f,g,i⟩ := grid_heats (in_range (split y hy)) h (t := 1) (by norm_num)
  exact ⟨by linarith only [h₀],
    separated hn (c := 20) (by norm_num) a e h₁ (by norm_num [radius]),
    separated hn (c := 16) (by norm_num) f b h₂ (by norm_num [radius]),
    separated hn (c := 4) (by norm_num) g c h₃ (by norm_num [radius]),
    separated hn (c := 12) (by norm_num) d i h₄ (by norm_num [radius])⟩

theorem reported_order {N : ℕ} (hn : 128 ≤ N) {y : ℝ} (hy : y ∈ Icc 0.6 0.601)
    {a b : ℝ}
    (ha : |a - resistance (wave (contactP direct) (interp N)) 1| ≤ 0.000000035)
    (hb : |b - resistance (wave (contactP (split y hy)) (interp N)) 1| ≤ 0.000000035) :
    b + (radius N 20 + 0.000000035) < a - (radius N 20 + 0.000000035) := by
  have h : 0 < N := by omega
  have hx := (grid_heats (in_range direct) h (t := 1) (by norm_num)).1
  have hz := (grid_heats (in_range (split y hy)) h (t := 1) (by norm_num)).1
  have he := wider_grid hn (c := 20) (by norm_num)
  have hr : radius 128 20 < 0.000000075 := by norm_num [radius]
  dsimp [radius] at he hr ⊢
  unfold response at *
  linarith only [(abs_le.mp ha).1,(abs_le.mp hb).2,(abs_le.mp hx).1,
    (abs_le.mp hz).2,he,hr,(five_gaps hy).2.1]

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.wider_grid
#print axioms Kasumi.Antiplane.separated
#print axioms Kasumi.Antiplane.grid_separates
#print axioms Kasumi.Antiplane.reported_order
