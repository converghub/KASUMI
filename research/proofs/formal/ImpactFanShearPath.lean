import ImpactFanShear

/-! Explicit particle trajectories through the shear fan. A negative
material label reaches the head and then the tail at finite times.
The curve parameter is the similarity coordinate, with increasing
physical time. -/
noncomputable section
namespace Kasumi.Impact.Fan.Shear
open Coupled

variable (a : Fluid) (u : ℝ) (f : ℝ → ℝ) (x t y q : ℝ) {l s : ℝ}

def elapsed (l s : ℝ) := -l * a.ρ / (rho a u s * C a u s)

def track (l s : ℝ) : X :=
  let τ := elapsed a u l s
  ![t + τ, x + s * τ, y, q + f l * τ]

theorem elapsed_pos (hl : l < 0) (hc : 0 < C a u s) : 0 < elapsed a u l s :=
  div_pos (mul_pos (neg_pos.mpr hl) a.density) (mul_pos (rho_pos a u hc) hc)

theorem elapsed_deriv (l : ℝ) (hc : 0 < C a u s) :
    HasDerivAt (elapsed a u l) (elapsed a u l s / C a u s) s := by
  have hr := rho_pos a u hc
  have hd : HasDerivAt (fun r => rho a u r * C a u r) (-rho a u s) s := by
    apply ((rho_deriv a u hc).mul (C_deriv a u s)).congr_deriv
    rw [div_mul_cancel₀ _ hc.ne',←slope_eq]
    ring
  apply ((hasDerivAt_const s (-l * a.ρ)).div hd (mul_pos hr hc).ne').congr_deriv
  rw [elapsed]
  field_simp
  ring

theorem elapsed_strict (hl : l < 0) {r : ℝ} (hr : 0 < C a u r) (h : s < r) :
    elapsed a u l s < elapsed a u l r := by
  have hc := C_decreasing a u h
  have hv : rho a u r < rho a u s :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (ratio_pos a u hr).le
      (div_lt_div_of_pos_right hc a.c_pos)
      (div_pos zero_lt_two (sub_pos.mpr a.g.exponent))) a.density
  exact div_lt_div_of_pos_left (mul_pos (neg_pos.mpr hl) a.density)
    (mul_pos (rho_pos a u hr) hr)
    (mul_lt_mul hv hc.le hr (rho_pos a u (hr.trans hc)).le)

theorem on_track (hl : l < 0) (hc : 0 < C a u s) :
    let z := track a u f x t y q l s
    t < z 0 ∧ xi x t z = s ∧ label a u x t z = l := by
  intro z
  have ht : t < z 0 := lt_add_of_pos_right _ (elapsed_pos a u hl hc)
  have he : z 0 - t = elapsed a u l s := add_sub_cancel_left _ _
  have hx : xi x t z = s := xi_eq x t ht (by rw [he]; rfl)
  refine ⟨ht,hx,?_⟩
  rw [label,hx,he,elapsed]
  have hr := rho_pos a u hc
  have h := a.density
  field_simp
  ring

/-- Each spatial component has physical velocity times the positive
time derivative. Thus both edge events belong to a single particle path. -/
theorem track_rate (hl : l < 0) (hc : 0 < C a u s) :
    let z := track a u f x t y q l s
    let D := elapsed a u l s / C a u s
    0 < D ∧ HasDerivAt (fun r => track a u f x t y q l r 0) D s ∧
    ∀ i : Axis, HasDerivAt (fun r => track a u f x t y q l r i.succ)
      ((body a u f x t).v z i * D) s := by
  obtain ⟨_,hxi,hlabel⟩ := on_track a u f x t y q hl hc
  have hd := elapsed_deriv a u l hc
  refine ⟨div_pos (elapsed_pos a u hl hc) hc,hd.const_add t,fun i => ?_⟩
  simp only [body,hlabel,hxi]
  fin_cases i
  · apply (((hasDerivAt_id' s).mul hd).const_add x).congr_deriv
    change 1 * elapsed a u l s + s * (elapsed a u l s / C a u s) =
      v a u s * (elapsed a u l s / C a u s)
    rw [v,add_mul,mul_div_cancel₀ _ hc.ne',one_mul,add_comm]
  · change HasDerivAt (fun _ => y) (0 * _) _
    rw [zero_mul]
    exact hasDerivAt_const _ _
  · exact (hd.const_mul (f l)).const_add q

theorem crossing (hf : ContDiff ℝ 2 f) {d : ℝ} (hd : -a.P < d) (hn : d < 0) (hl : l < 0) :
    let start := track a u f x t y q l (head a u)
    let stop := track a u f x t y q l (tail a u d)
    let b := body a u f x t
    t < start 0 ∧ start 0 < stop 0 ∧
    Pulse.curl₂ b start = -deriv f l ∧
    Pulse.curl₂ b stop = rhoStar a d / a.ρ * Pulse.curl₂ b start ∧
    (Pulse.curl₂ b start ≠ 0 → |Pulse.curl₂ b stop| < |Pulse.curl₂ b start|) := by
  have hh : 0 < C a u (head a u) := by rw [(head_values a u).1]; exact a.c_pos
  have ht := C_pos a u hd le_rfl
  obtain ⟨h₁,h₂,h₃⟩ := on_track a u f x t y q hl hh
  obtain ⟨k₁,k₂,k₃⟩ := on_track a u f x t y q hl ht
  refine ⟨h₁,add_lt_add_left (elapsed_strict a u hl ht (ordered a u hd hn).1) t,?_,
    attenuation a u f hf x t hd hn h₁ k₁ h₂ k₂ (h₃.trans k₃.symm)⟩
  rw [head_curl a u f hf x t h₁ h₂,←head_label a u x t h₁ h₂,h₃]

end Kasumi.Impact.Fan.Shear
#print axioms Kasumi.Impact.Fan.Shear.elapsed_pos
#print axioms Kasumi.Impact.Fan.Shear.elapsed_deriv
#print axioms Kasumi.Impact.Fan.Shear.elapsed_strict
#print axioms Kasumi.Impact.Fan.Shear.on_track
#print axioms Kasumi.Impact.Fan.Shear.track_rate
#print axioms Kasumi.Impact.Fan.Shear.crossing
