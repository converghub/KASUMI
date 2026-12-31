import ImpactFluxIdentify

/-! Pointwise minimax error for any estimator observing the EOS, density and velocity drop. The two extremal errors are approached but need not be attained. -/
noncomputable section
namespace Kasumi.Impact.CubicFlux
open Real Set Filter Shape
open scoped Topology

variable {g r t x y : ℝ}

variable (a : Fluid) {d : ℝ}


variable {u : ℝ}

def Guarantee (a : Fluid) (u z ε : ℝ) : Prop :=
  ∀ p : Fluid × ℝ, data a u p → |p.1.heat p.2 - z| ≤ ε

theorem guarantee_iff (hu : 0 < u) (z ε : ℝ) :
    Guarantee a u z ε ↔ scale a u + |z-2*scale a u| ≤ ε := by
  have hs := scale_pos a hu
  rw [← le_sub_iff_add_le',abs_le]
  constructor
  · intro h
    have hI : Ioo (scale a u) (3*scale a u) ⊆ Icc (z-ε) (z+ε) := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := attain a hu hq
      obtain ⟨h₁,h₂⟩ := abs_le.mp (h p hp)
      exact ⟨by linarith,by linarith⟩
    have hc := closure_minimal hI isClosed_Icc
    have he : scale a u < 3*scale a u := by linarith
    rw [closure_Ioo he.ne] at hc
    have h₁ := (hc (left_mem_Icc.mpr he.le)).1
    have h₂ := (hc (right_mem_Icc.mpr he.le)).2
    exact ⟨by linarith,by linarith⟩
  rintro ⟨h₁,h₂⟩ ⟨b,d⟩ hp
  have hq := in_range a hp
  dsimp only
  exact abs_le.mpr ⟨by linarith [hq.1],by linarith [hq.2]⟩

theorem minimax (hu : 0 < u) (z : ℝ) :
    Guarantee a u z (scale a u) ↔ z = 2*scale a u := by
  rw [guarantee_iff a hu]
  simp [sub_eq_zero]

end Kasumi.Impact.CubicFlux
#print axioms Kasumi.Impact.CubicFlux.guarantee_iff
#print axioms Kasumi.Impact.CubicFlux.minimax
