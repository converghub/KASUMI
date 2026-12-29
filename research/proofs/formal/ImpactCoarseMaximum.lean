import ImpactCoarseOptimalGrid

/-! The maximum covers the total apparent internal-energy excess,
including tangential motion. Cells may have unequal widths and
nonmatching faces. Only the maximizing witness uses a regular row
spacing. The formulas apply while each wave is inside its layer. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory Finset

def cartesianCosts (f : Frame) (l r H Y : ℝ) : Set ℝ :=
  {v | ∃ (k : ℕ) (m : Fin k → Measure Vec), slab l r = ∑ j, m j ∧
    (∀ j, Cartesian H Y (m j)) ∧ v = ∑ j, (resolved f (m j) - thermalCell f (m j))}

variable {f : Frame} {D : Front} {H l x r K c Y : ℝ}

theorem grid_cost {C : Type*} [Fintype C] {m : C → Measure Vec}
    (h : Moments f (slab l r)) (hp : slab l r = ∑ j, m j) :
    (∑ j, (resolved f (m j) - thermalCell f (m j))) = ∑ j, hidden f (m j) :=
  sum_congr rfl fun j _ => conservative_identity (moments_piece h hp j)

theorem cartesian_maximum (h : LayerCell f (slab l r) D x (fun p => K*p 1+c))
    (hh : 0 < H) (hl : H ≤ x-l) (hr : H ≤ r-x) (n : ℕ) :
    IsGreatest (cartesianCosts f l r H (dy n))
      (peak D * H + massCell f (slab l r) * (K*dy n)^2 / 24) := by
  constructor
  · obtain ⟨k,m,hp,hw,he⟩ := optimal_grid h.moments h.cut hh hl hr n
    refine ⟨k,m,hp,fun j => row_box (hw j),?_⟩
    rw [grid_cost h.moments hp,uniform_cost h hp hw,he]
  rintro _ ⟨k,m,hp,hw,rfl⟩
  rw [grid_cost h.moments hp]
  exact cartesian_bound h hp hh.le hw

theorem transverse_resolution (h : LayerCell f (slab l r) D x (fun p => K*p 1+c))
    (hh : 0 < H) (hl : H ≤ x-l) (hr : H ≤ r-x) (n : ℕ) (b : ℝ) :
    (∀ v ∈ cartesianCosts f l r H (dy n), v ≤ b) ↔
      peak D * H + massCell f (slab l r) * (K*dy n)^2 / 24 ≤ b := by
  have hm := cartesian_maximum h hh hl hr n
  exact ⟨fun hb => hb _ hm.1,fun hb _ hv => (hm.2 hv).trans hb⟩

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) {t : ℝ}

theorem water_maximum (h : S.Oriented) (ht : 0 < t) (he : t < S.arrive) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℝ, 0 < H → H ≤ ε → ∀ n : ℕ,
      IsGreatest (cartesianCosts (stateAt d w b i t) (S.water.v*t) S.depth H (dy n))
        (pressurePeak S.water.a S.water.d * H + waterMass S * (d.α * dy n)^2 / 24) := by
  have ha := liquid_layer d w b i h ht he.le
  have hl := mul_lt_mul_of_pos_right S.water.faster ht
  have hr := (mul_lt_mul_of_pos_left he S.water.speed_pos).trans_eq S.timing
  have hm : massCell (stateAt d w b i t) (slab (S.water.v*t) S.depth) = waterMass S := by
    rw [layer_mass ha hl.le hr.le]
    have h₀ := front_balance S t
    simp only [width,path_pos,still_pos,zero_add,sub_zero] at h₀
    exact h₀
  refine ⟨_,lt_min (sub_pos.mpr hl) (sub_pos.mpr hr),fun _ hh hs n => ?_⟩
  have hp := cartesian_maximum ha hh (le_min_iff.mp hs).1 (le_min_iff.mp hs).2 n
  rwa [hm,pressure_peak] at hp

theorem steel_maximum (h : S.Oriented) (ht : S.arrive < t) (he : t < w.finish) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℝ, 0 < H → H ≤ ε → ∀ n : ℕ,
      IsGreatest (cartesianCosts (stateAt d w b i t) (solidEdge S t) w.right H (dy n))
        (peak (plateFront S h) * H + steelMass w * (d.rate * dy n)^2 / 24) := by
  have ha := plate_layer d w b i h ht he.le
  have hl : solidEdge S t < solidTip S t :=
    add_lt_add_left (mul_lt_mul_of_pos_right h (sub_pos.mpr ht)) _
  have hr : solidTip S t < w.right :=
    (add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right he _) S.solid.speed) _).trans_le
      w.final
  have hm : massCell (stateAt d w b i t) (slab (solidEdge S t) w.right) = steelMass w := by
    rw [layer_mass ha hl.le hr.le]
    have h₀ := plate_balance w h t
    simp only [width,aligned,path_pos,still_pos] at h₀
    exact h₀
  refine ⟨_,lt_min (sub_pos.mpr hl) (sub_pos.mpr hr),fun _ hh hs n => ?_⟩
  have hp := cartesian_maximum ha hh (le_min_iff.mp hs).1 (le_min_iff.mp hs).2 n
  rwa [hm] at hp

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.grid_cost
#print axioms Kasumi.Impact.Coarse.cartesian_maximum
#print axioms Kasumi.Impact.Coarse.transverse_resolution
#print axioms Kasumi.Impact.Coarse.water_maximum
#print axioms Kasumi.Impact.Coarse.steel_maximum
