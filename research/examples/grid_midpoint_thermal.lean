import grid_midpoint_trajectory

noncomputable section
namespace Kasumi.Grid.Mesh.Midpoint
open Finset

variable {I R : Type} [Fintype I] [Fintype R]
variable (g : Mesh I R)

/-! The heat readings are norms squared in separate channels. We first
bound the joint vector of their square roots and then each component.
The only residual is the momentum defect of the reported trajectory. -/

variable {h : ℝ}

theorem root_gaps {J : Type} (s : Finset J) (u v : J → ℝ) :
    (Real.sqrt (∑ j ∈ s, (u j)^2) - Real.sqrt (∑ j ∈ s, (v j)^2))^2 ≤
      ∑ j ∈ s, (u j-v j)^2 := by
  have c := Real.sum_mul_le_sqrt_mul_sqrt s u v
  have l : (∑ j ∈ s, (u j-v j)^2) =
      (∑ j ∈ s, ((u j)^2-2*(u j*v j)+(v j)^2)) :=
    sum_congr rfl fun j _ => by ring
  rw [sub_sq,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),l,
    sum_add_distrib,sum_sub_distrib,← mul_sum]
  linarith only [c]

def mode (h : ℝ) (x : ℕ → State I) (k : Fin 4) (j : ℕ × R) :=
  Real.sqrt (if g.channel j.2 = k then h * g.drag j.2 else 0) *
    g.row (mid x j.1) j.2

omit [Fintype R] in
theorem mode_sub (h : ℝ) (x y : ℕ → State I) (k : Fin 4) (j : ℕ × R) :
    mode g h (x-y) k j = mode g h x k j - mode g h y k j := by
  simp only [mode,mid,Pi.sub_apply,Prod.snd_sub,mid_sub,row_sub,mul_sub]

theorem H_modes (hh : 0 ≤ h) (x : ℕ → State I) (N : ℕ) (k : Fin 4) :
    H g h x N k = ∑ j ∈ range N ×ˢ (univ : Finset R), (mode g h x k j)^2 := by
  rw [sum_product]
  refine sum_congr rfl fun n _ => ?_
  rw [heat,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  dsimp only [mode]
  split
  · rw [mul_pow,Real.sq_sqrt (mul_nonneg hh (g.dissipative r)),mul_assoc]
  simp

theorem channel_control (hh : 0 ≤ h) (x y : ℕ → State I) (N : ℕ) (k : Fin 4) :
    (Real.sqrt (H g h x N k) - Real.sqrt (H g h y N k))^2 ≤ H g h (x-y) N k := by
  simp only [H_modes g hh,mode_sub]
  exact root_gaps _ _ _

theorem channels_joint (hh : 0 ≤ h) (x y : ℕ → State I) (N : ℕ) :
    (∑ k, (Real.sqrt (H g h x N k) - Real.sqrt (H g h y N k))^2) ≤
      loss g h x y N := by
  apply (sum_le_sum (s := univ) (fun k _ => channel_control g hh x y N k)).trans
  rw [total_heat]
  simp only [mid,Pi.sub_apply,Prod.snd_sub,mid_sub,loss,le_refl]

theorem field_and_heat (hh : 0 ≤ h) (f : ℕ → Field I) (x : ℕ → State I) (N : ℕ)
    (hx : ∀ n < N, Kinematic h (x n) (x (n+1))) :
    let y := solve g h f (x 0)
    g.square (x N-y N) +
      2*(∑ k, (Real.sqrt (H g h x N k) - Real.sqrt (H g h y N k))^2) ≤
      (budget g h f x N)^2 := by
  exact (add_le_add_left (mul_le_mul_of_nonneg_left (channels_joint g hh _ _ N)
    zero_le_two) _).trans (prefix_error g hh f x N hx)

theorem heat_error (hh : 0 ≤ h) (f : ℕ → Field I) (x : ℕ → State I) (N : ℕ)
    (hx : ∀ n < N, Kinematic h (x n) (x (n+1))) (k : Fin 4) :
    let y := solve g h f (x 0)
    |Real.sqrt (H g h x N k) - Real.sqrt (H g h y N k)| ≤
      budget g h f x N / Real.sqrt 2 := by
  let y := solve g h f (x 0)
  have a : (Real.sqrt (H g h x N k) - Real.sqrt (H g h y N k))^2 ≤
      loss g h x y N := by
    apply le_trans _ (channels_joint g hh x y N)
    exact single_le_sum
      (f := fun i => (Real.sqrt (H g h x N i) - Real.sqrt (H g h y N i))^2)
      (fun _ _ => sq_nonneg _) (mem_univ k)
  apply le_of_sq_le_sq _ (div_nonneg (budget_nonneg _ _ _ _ _) (Real.sqrt_nonneg _))
  rw [div_pow,Real.sq_sqrt zero_le_two,sq_abs]
  have j := prefix_error g hh f x N hx
  change g.square (x N-y N) + 2*loss g h x y N ≤ _ at j
  change (Real.sqrt (H g h x N k) - Real.sqrt (H g h y N k))^2 ≤ _
  linarith only [j,a,g.square_nonneg (x N-y N)]

theorem heat_bar {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : |Real.sqrt a - Real.sqrt b| ≤ d / Real.sqrt 2) :
    |b-a| ≤ Real.sqrt (2*a)*d + d^2/2 := by
  let t := d/Real.sqrt 2
  obtain ⟨l,u⟩ := abs_le.mp h
  change -t ≤ _ at l
  change _ ≤ t at u
  have j : 0 ≤ t := (abs_nonneg _).trans h
  have g₁ := pow_le_pow_left₀ (Real.sqrt_nonneg b)
    (show Real.sqrt b ≤ Real.sqrt a + t by linarith only [l]) 2
  have g₂ := mul_nonneg (show 0 ≤ Real.sqrt b - (Real.sqrt a - t) by
      linarith only [u]) (Real.sqrt_nonneg a)
  have g₃ := sq_nonneg (Real.sqrt b - Real.sqrt a)
  have k : t^2 = d^2 / 2 := by
    rw [show t = d / Real.sqrt 2 from rfl, div_pow,Real.sq_sqrt zero_le_two]
  have i : Real.sqrt (2*a)*d = 2 * Real.sqrt a * t := by
    rw [Real.sqrt_mul zero_le_two]
    unfold t
    rw [← mul_div_assoc,eq_div_iff (by positivity : Real.sqrt 2 ≠ 0)]
    linear_combination (Real.sqrt a * d) * Real.sq_sqrt zero_le_two
  rw [i,← k,abs_le]
  constructor <;> linarith only [Real.sq_sqrt ha,Real.sq_sqrt hb,g₁,g₂,g₃,sq_nonneg t]

end Kasumi.Grid.Mesh.Midpoint
end

#print axioms Kasumi.Grid.Mesh.Midpoint.root_gaps
#print axioms Kasumi.Grid.Mesh.Midpoint.mode_sub
#print axioms Kasumi.Grid.Mesh.Midpoint.H_modes
#print axioms Kasumi.Grid.Mesh.Midpoint.channel_control
#print axioms Kasumi.Grid.Mesh.Midpoint.channels_joint
#print axioms Kasumi.Grid.Mesh.Midpoint.field_and_heat
#print axioms Kasumi.Grid.Mesh.Midpoint.heat_error
#print axioms Kasumi.Grid.Mesh.Midpoint.heat_bar
