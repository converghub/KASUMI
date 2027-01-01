import transmission_interface
import free_pde

/-! A transported transverse velocity V(X) in the fluids changes the
vorticity sampled by a shock. It does not feed back into normal pressure.
The solid admits uniform transverse translation. -/
noncomputable section
namespace Kasumi.Transmission
open Coupled

def layered (P V : ℝ → ℝ) (t : ℝ) (X : Vec) : Vec :=
  X + Pi.single 0 (P (X 0) - X 0) + Pi.single 1 (t*V (X 0))

def triangular (j s : ℝ) : Mat := ![![j,0,0],![s,1,0],![0,0,1]]

theorem layered_injective {P : ℝ → ℝ} (hp : StrictMono P) (V : ℝ → ℝ) (t : ℝ) :
    Function.Injective (layered P V t) := by
  intro X Y h
  have ht (i : Axis) := congrFun h i
  have h0 : X 0 = Y 0 := hp.injective (by simpa [layered,Pi.single_apply] using ht 0)
  funext i
  fin_cases i
  · exact h0
  · simpa [layered,Pi.single_apply,h0] using ht 1
  · simpa [layered,Pi.single_apply] using ht 2

theorem layered_gradient {P V : ℝ → ℝ} {X : Vec} {j s : ℝ}
    (hp : HasDerivAt P j (X 0)) (hv : HasDerivAt V s (X 0)) (t : ℝ) :
    FreeBoundary.spatial (layered P V t) X = triangular j (t*s) := by
  let e (i : Axis) : ℝ →L[ℝ] Vec := ContinuousLinearMap.single ℝ (fun _ : Axis => ℝ) i
  have hh := (hasFDerivAt_apply (𝕜 := ℝ) 0 X)
  have ha := (e 0).hasFDerivAt.comp X ((hp.sub (hasDerivAt_id' _)).comp_hasFDerivAt X hh)
  have hb := (e 1).hasFDerivAt.comp X ((hv.const_mul t).comp_hasFDerivAt X hh)
  have hf := ((hasFDerivAt_id (𝕜 := ℝ) X).add ha).add hb
  funext i k
  unfold FreeBoundary.spatial
  have he : layered P V t = fun Z : Vec => id Z +
      (e 0 ∘ (fun x => P x - x) ∘ (fun y : Vec => y 0)) Z +
      (e 1 ∘ (fun x => t * V x) ∘ (fun y : Vec => y 0)) Z := rfl
  rw [he,hf.fderiv]
  let Y : Vec := Pi.single k 1
  change (Y + (Pi.single 0 ((j-1)*Y 0) : Vec) + (Pi.single 1 ((t*s)*Y 0) : Vec)) i = _
  fin_cases i <;> fin_cases k <;> simp [triangular,Y,Pi.single_apply]

theorem normal_response (a : Medium) (x s : ℝ) (h : a.mu = 0 ∨ s = 0) :
    jac (triangular x s) = x ∧
    stored a x = 1/x + a.mu * FreeBoundary.elastic (triangular x s) ∧
    pressure a x = 1/x^2 - a.mu * FreeBoundary.piola (triangular x s) 0 0 ∧
    a.mu * FreeBoundary.piola (triangular x s) 1 0 = 0 ∧
    a.mu * FreeBoundary.piola (triangular x s) 2 0 = 0 := by
  rcases h with h | rfl
  · simp [jac,Matrix.det_fin_three,triangular,stored,pressure,h]
  · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := reduction a x
    rw [show triangular x 0 = axial x from rfl,h₄,h₅,mul_zero]
    exact ⟨h₁,h₂,h₃,rfl,rfl⟩

theorem transverse_time (ρ y v γ t : ℝ) :
    HasDerivAt (fun τ : ℝ => y + τ*v) v t ∧
    HasDerivAt (fun τ : ℝ => τ*γ) γ t ∧
    HasDerivAt (fun _ : ℝ => ρ*v) 0 t ∧
    HasDerivAt (fun _ : ℝ => ρ*v^2/2) 0 t := by
  refine ⟨?_,?_,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  · simpa only [one_mul] using (((hasDerivAt_id' t).mul_const v).const_add y)
  · simpa only [one_mul] using ((hasDerivAt_id' t).mul_const γ)

theorem curl_trace {V : ℝ → ℝ} {X s x j : ℝ} (hv : HasDerivAt V s X) (hj : 0 < j) :
    HasDerivAt (fun y => V (X+(y-x)/j)) (s/j) x := by
  have h : HasDerivAt (fun y => X+(y-x)/j) (1/j) x :=
    (((hasDerivAt_id' x).sub_const x).div_const j).const_add X
  have he : HasDerivAt V s (X+(x-x)/j) := by simpa using hv
  convert he.comp x h using 1
  field_simp

theorem curl_gain {p q s : ℝ} (a : Medium) (hp : 1 ≤ p) (hq : p < q) (hs : s ≠ 0) :
    |s / J a p| < |s / J a q| := by
  have hx := (stretch_spec a hp).1.1
  have hy := (stretch_spec a (hp.trans hq.le)).1.1
  rw [abs_div,abs_div,abs_of_pos hx,abs_of_pos hy]
  exact div_lt_div_of_pos_left (abs_pos.mpr hs) hy (J_falls a hp (hp.trans hq.le) hq)

end Kasumi.Transmission
end
#print axioms Kasumi.Transmission.layered_injective
#print axioms Kasumi.Transmission.layered_gradient
#print axioms Kasumi.Transmission.normal_response
#print axioms Kasumi.Transmission.transverse_time
#print axioms Kasumi.Transmission.curl_trace
#print axioms Kasumi.Transmission.curl_gain
