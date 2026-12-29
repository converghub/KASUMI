import ImpactCoarseAmplification

/-! Worst total projected energy over all rectangular partitions of
the incident gas layer. An arbitrary continuous transported profile
with a derivative bound contributes a uniformly quadratic remainder.
The leading pressure coefficient is therefore sharp independently
of transverse resolution and the chosen vorticity. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory Finset Filter
open scoped Topology

def worst (f : Frame) (l r H Y : ℝ) := sSup (cartesianCosts f l r H Y)

variable {f : Frame} {D : Front} {l r H Y x K : ℝ} {v : Vec → ℝ}

theorem row_fits (hy : 0 < Y) : ∃ n : ℕ, dy n ≤ Y :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hy).exists

theorem row_finer {μ : Measure Vec} (hy : x ≤ Y)
    (hu : UniformRows H x μ) : Cartesian H Y μ := by
  obtain ⟨B,a,b,ha,hw,he,hb⟩ := hu
  exact ⟨B,a,b,ha,hw,he.trans_le hy,hb⟩

theorem worst_bounds (h : LayerCell f (slab l r) D x v)
    (hg : Slope f (slab l r) 0 K)
    (hh : 0 < H) (hl : H ≤ x-l) (hr : H ≤ r-x) (hy : 0 < Y) :
    worst f l r H Y ∈ Set.Icc (peak D * H)
      (peak D * H + massCell f (slab l r) * (K*H)^2 / 8) := by
  have he : ∀ z ∈ cartesianCosts f l r H Y,
      z ≤ peak D * H + massCell f (slab l r) * (K*H)^2 / 8 := by
    rintro _ ⟨k,m,hp,hw,rfl⟩
    rw [grid_cost h.moments hp]
    have ha := slice_bound h.moments h.cut hp hh.le (fun j => cartesian_slice x (hw j))
    have hb := (tangential_mesh h hg hp (fun j => cartesian_extent (hw j))).2
    linarith only [ha,hb]
  obtain ⟨n,hn⟩ := row_fits hy
  obtain ⟨k,m,hp,hw,hm⟩ := optimal_grid h.moments h.cut hh hl hr n
  have ht := fun j => row_finer hn (hw j)
  have hv : (∑ j, hidden f (m j)) ∈ cartesianCosts f l r H Y :=
    ⟨k,m,hp,ht,(grid_cost h.moments hp).symm⟩
  have hd := (tangential_mesh h hg hp (fun j => cartesian_extent (ht j))).1
  rw [hm] at hd
  exact ⟨(sub_nonneg.mp hd).trans (le_csSup ⟨_,fun _ => he _⟩ hv),csSup_le ⟨_,hv⟩ he⟩

theorem worst_limit (h : LayerCell f (slab l r) D x v)
    (hg : Slope f (slab l r) 0 K) (hl : l < x) (hr : x < r)
    {Y : ℝ → ℝ} (hy : ∀ H, 0 < H → 0 < Y H) :
    Tendsto (fun H => worst f l r H (Y H) / H) (𝓝[>] (0:ℝ)) (𝓝 (peak D)) := by
  let C := massCell f (slab l r) * K^2 / 8
  have hu : Tendsto (fun H => peak D + C * H) (𝓝[>] (0:ℝ)) (𝓝 (peak D)) := by
    simpa only [mul_zero,add_zero] using
      ((show Continuous (fun H => peak D + C*H) by fun_prop).continuousWithinAt.tendsto
        (s := Set.Ioi (0:ℝ)) (x := 0))
  have he : ∀ᶠ H in 𝓝[>] (0:ℝ),
      worst f l r H (Y H) / H ∈ Set.Icc (peak D) (peak D + C*H) := by
    filter_upwards [Ioc_mem_nhdsGT (lt_min (sub_pos.mpr hl) (sub_pos.mpr hr))] with H hh
    obtain ⟨ha,hb⟩ := le_min_iff.mp hh.2
    have hs := worst_bounds h hg hh.1 ha hb (hy H hh.1)
    exact ⟨(le_div_iff₀ hh.1).mpr hs.1,(div_le_iff₀ hh.1).mpr
      (hs.2.trans_eq (by unfold C; ring))⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (he.mono fun _ hp => hp.1) (he.mono fun _ hp => hp.2)

theorem incident_worst (d : Setup) {S : Stack} (w : Window S) (b i : Bool)
    (h : S.Oriented) {t : ℝ} (ht : w.start < t) (he : t < 0)
    {Y : ℝ → ℝ} (hy : ∀ H, 0 < H → 0 < Y H) :
    Tendsto (fun H => worst (stateAt d w b i t) w.left 0 H (Y H) / H) (𝓝[>] (0:ℝ))
      (𝓝 (pressurePeak S.gas.a S.gas.d)) := by
  have hl := w.initial.trans_lt (mul_lt_mul_of_pos_left ht S.gas.speed_pos)
  have hr := mul_neg_of_pos_of_neg S.gas.speed_pos he
  obtain ⟨K,hk,hg⟩ := has_gas_gradient w t
  rw [←pressure_peak]
  exact worst_limit (gas_layer d w b i h ⟨ht.le,he.le⟩)
    (gas_slope d w b i h ⟨ht.le,he.le⟩ hk hg) hl hr hy

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.row_fits
#print axioms Kasumi.Impact.Coarse.row_finer
#print axioms Kasumi.Impact.Coarse.worst_bounds
#print axioms Kasumi.Impact.Coarse.worst_limit
#print axioms Kasumi.Impact.Coarse.incident_worst
