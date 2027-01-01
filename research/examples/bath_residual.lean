import bath_response

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


variable {b β : ℝ} {A : ℝ → ℝ} {g : Profile} {u v F : Flow} {e z r : ℝ}

/-- Any continuous reconstruction, even one missing the boundary conditions.
The defect is a supremum over the whole slab, not just the vertices. -/
theorem path_residual (hb : b ∈ slab) (hβ : β ∈ slab) (ha : Continuous A)
    (hg : Initial b g) (h : Response b β A g u) (w : Block)
    (hr : dist w (step β ha hg w) ≤ r) : Near u (safe w) (2*r) := by
  obtain ⟨z,hz,_⟩ := block_exists hβ hb ha hg
  have hp := response_unique hb hβ hg h (fixed_solves hb hβ ha hg hz)
  have hd := (contraction hβ hb ha hg).dist_le_of_fixedPoint w (y := z) hz
  push_cast at hd
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1-1/2)] at hd
  intro i t ht x hx
  rw [hp i t ht x hx]
  apply (block_near z w i t ht x hx).trans
  rw [dist_comm]
  linarith only [hd,hr]

/-- Alternatively, separate the initial error and the differential defect
when the boundary scattering is imposed exactly. -/
theorem source_residual (hb : b ∈ slab) (hβ : β ∈ slab) (hg : Initial b g)
    (h : Response b β A g u) (hv : RaySystem b v F) (hc : ∀ i, Box 0 1 1 (v i))
    (hs : Controlled v 1) (hi : ∀ i, ∀ x ∈ slab, |g i x - v i 0 x| ≤ z)
    (hr : Near (drive β A g v) F r) : Near u v (2*(z+r)) := by
  let m := dist (readOn u h.solves.cont) (readOn v hc)
  have hm : 0 ≤ m := dist_nonneg
  have he := (metric_estimate h.solves.cont hc hm).mp le_rfl
  have hd := drive_error hβ A g h.solves.cont hc (solution_bound hb hβ hg h) hs he
  have hf : Controlled (drive β A g u-F) (m/2+r) := by
    intro i t ht x hx
    exact (abs_sub_le _ (drive β A g v i t x) _).trans
      (add_le_add (hd i t ht x hx) (hr i t ht x hx))
  have hk := uniform_estimate hb (ray_diff (run_system h) hv) hf
    (d := z) (fun i x hx => by simpa only [Pi.sub_apply,h.initial i x hx] using hi i x hx)
  have hp : 0 ≤ z+(m/2+r) := (abs_nonneg _).trans (hk 0 0 ⟨le_rfl,zero_le_one⟩ 0 ⟨le_rfl,zero_le_one⟩)
  have hh : m ≤ z+(m/2+r) := (metric_estimate h.solves.cont hc hp).mpr hk
  intro i t ht x hx
  exact (he i t ht x hx).trans (by linarith only [hh])

theorem observable_error (he : Near u v e) (i : Idx) {t x : ℝ} (ht : t ∈ slab) (hx : x ∈ slab) :
    let j := flipRay i
    |speed (u i t x) (u j t (1-x)) - speed (v i t x) (v j t (1-x))| ≤ e ∧
    |shear (u i t x) (u j t (1-x)) - shear (v i t x) (v j t (1-x))| ≤ 2*e := by
  have ha := abs_le.mp (he i t ht x hx)
  have hb := abs_le.mp (he (flipRay i) t ht (1-x)
    ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩)
  dsimp only [speed,shear]
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.path_residual
#print axioms Kasumi.Bath.source_residual
#print axioms Kasumi.Bath.observable_error
