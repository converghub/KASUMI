import PressureWorkStationary

/-! Exact work error at any parameter differs from the transported supporting line by the pressure displacement energy. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  {u : Vec E} (p : Vec V) (f : Vec E) {b : ℝ} (hb : b ∈ Domain)
  {z : Vec V} (hz : Solves (interpolate g k hb) u z)

def rate (p z : Vec V) := (sqN (k.s-g.s) z-sqN (k.s-g.s) p)/2
def spread (u : Vec E) (z : Vec V) :=
  energy g (solution g u 0-z)+energy k (solution k u 0-z)

omit [Fintype E] in
theorem fixed_path (u : Vec E) (b : ℝ) : convex b u u=u := by rw [convex]; module

include hs hw hz

theorem tangent_gap (t : ℝ) (ht : t ∈ Domain) :
    workAt g k u p f b+(t-b)*rate g k p z-workAt g k u p f t =
      energy (interpolate g k ht) (solution (interpolate g k ht) u 0-z)/2 := by
  let a := fun _ : ℝ => z
  have hj := plane_gap g k hs hw u p f a b b hb
  have hk := plane_gap g k hs hw u p f a b t ht
  have hs' := plane_line g k u p f a (fun _ => 0) b t
  simp only [oracle,line,storage_rate g k hs hw,a] at hs'
  rw [any_gauge _ u hz (solved ..)] at hj
  rw [energy_swap]
  unfold rate
  unfold a at hj hk
  linarith only [hj,hk,hs']

theorem rate_upper (t : ℝ) (ht : t ∈ Domain) :
    workAt g k u p f t ≤ workAt g k u p f b+(t-b)*rate g k p z := by
  rw [←sub_nonneg,tangent_gap g k hs hw p f hb hz t ht]
  exact div_nonneg (energy_nn ..) zero_le_two

theorem tangent_cap (t : ℝ) (ht : t ∈ Domain) (c : ℝ)
    (hc : 0 ≤ c) (h₀ : c ≤ 1-t) (h₁ : c ≤ t) :
    2*c*(workAt g k u p f b+(t-b)*rate g k p z-workAt g k u p f t)
      ≤ (t-b)^2*spread g k u z := by
  rw [tangent_gap g k hs hw p f hb hz t ht]
  have ha : Solves (interpolate g k hb) (convex b u u) z := by rw [fixed_path]; exact hz
  have hd : Solves (interpolate g k ht) (convex t u u)
      (solution (interpolate g k ht) u 0) := by rw [fixed_path]; exact solved ..
  unfold spread
  linarith only [quadratic_movement g k hb ht hs ha hd hc h₀ h₁ (solved g u 0) (solved k u 0)]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.fixed_path
#print axioms Kasumi.PressureWork.tangent_gap
#print axioms Kasumi.PressureWork.rate_upper
#print axioms Kasumi.PressureWork.tangent_cap
