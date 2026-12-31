import ImpactFluxPiston

/-! The heat measurement identifies both upstream pressure and pressure rise uniquely when density, velocity decrease and EOS are known. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable (a : Fluid) {d : ℝ}


variable {u q : ℝ} {b : Fluid}

def data (a : Fluid) (u : ℝ) (p : Fluid × ℝ) :=
  p.1.g = a.g ∧ p.1.ρ = a.ρ ∧ 0 < p.2 ∧ p.1.v p.2 = u

def scale (a : Fluid) (u : ℝ) := baseline a.g.γ a.ρ u

theorem scale_pos (hu : 0 < u) : 0 < scale a u := by
  have hg := a.g.exponent
  have hp := a.density
  unfold scale baseline
  positivity

theorem in_range (h : data a u (b,d)) : b.heat d ∈ Ioo (scale a u) (3*scale a u) := by
  obtain ⟨hg,hp,hd,hv⟩ := h
  change b.g = a.g at hg
  change b.ρ = a.ρ at hp
  change b.v d = u at hv
  simpa only [scale,hg,hp,hv] using velocity_law b hd

theorem attain (hu : 0 < u) (hq : q ∈ Ioo (scale a u) (3*scale a u)) :
    ∃ p : Fluid × ℝ, data a u p ∧ p.1.heat p.2 = q := by
  have hs := scale_pos a hu
  have he : q / scale a u ∈ Ioo (1:ℝ) 3 := by
    rw [mem_Ioo,lt_div_iff₀ hs,div_lt_iff₀ hs,one_mul]
    exact hq
  obtain ⟨r,hr,hr'⟩ := (bijection a.g.exponent).surjOn he
  refine ⟨(initial_state a hu hr, jumpFor a.ρ u r),
    ⟨rfl,rfl,prescribed_pos a hu hr.1,prescribed_u a hu hr⟩,?_⟩
  have hd := prescribed_pos a hu hr.1
  dsimp only
  rw [exact _ hd,velocity_cube _ hd.le,prescribed_r,prescribed_u]
  change scale a u * normalized a.g.γ r = q
  rw [hr',mul_div_cancel₀ _ hs.ne']

theorem recover_pressure (hd : 0 < d) : effective a.g.γ d (a.r d) = a.P := by
  have hg := zero_lt_one.trans a.g.exponent
  have hr := sub_pos.mpr (a.r_gt hd)
  have he := Caloric.compression a hd.le
  unfold Fluid.K Fluid.A Fluid.B at he
  rw [effective,div_eq_iff (by positivity)]
  linarith only [he]

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.scale_pos
#print axioms Kasumi.Impact.CubicFlux.in_range
#print axioms Kasumi.Impact.CubicFlux.attain
#print axioms Kasumi.Impact.CubicFlux.recover_pressure
