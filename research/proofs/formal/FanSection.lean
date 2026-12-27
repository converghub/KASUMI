import FanProbe

noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord
open intervalIntegral
open Buried (Gauge Train testSum measured transform)

variable (v : Probe) (i : I) (D B z r : ℝ)
variable {w : Field} {t l u : ℝ}
  (hl : ∀ y ∈ uIcc l u, Local w t (r*y))

def slipIntegral (r t : ℝ) (w : Field) (l u : ℝ) (n : ℕ) := ∫ y in l..u, term w t (r*y) n

include hl
theorem term_ct (n : ℕ) : ContinuousOn (fun y => term w t (r*y) n) (uIcc l u) := by
  intro y hy
  have e := (hl y hy).slip_dx.continuousAt
  have f : ContinuousAt (fun u => w.a t (r*u)) y :=
    e.comp (f:=fun u => r*u) (continuousAt_const.mul (continuousAt_id' y))
  exact (continuousAt_const.mul (f.pow n)).continuousWithinAt

theorem integrals (ht : 0 ≤ t) (d : ℝ)
    (hd : ∀ x, v.tangent ((z+w.base.v t x)*thin t) =
      v.tangent ((z+w.base.v t x+s i*w.base.a t)*thin t)+d) :
    sectionOf D B z r t (probe v i) w l u =
      Buried.sectionOf D (fun _ => z) 0 t r (compare v i B t) w.base l u+
      oddWeight v i B*slipIntegral r t w l u 1+evenWeight v i*slipIntegral r t w l u 2+
      (u-l)*(j i*d*w.base.ρ t) := by
  have hc : ContinuousOn (fun y =>
      compare v i B t (Buried.value D (fun _ => z) 0 w.base t (r*y))) (uIcc l u) := by
    intro y hy
    exact ((compare_ct v i D B z t (hl y hy)).comp (f:=fun u => r*u)
      (continuousAt_const.mul (continuousAt_id' y))).continuousWithinAt
  have h₀ := hc.intervalIntegrable (μ:=MeasureTheory.volume)
  have h₁ := ((term_ct r hl 1).intervalIntegrable (μ:=MeasureTheory.volume)).const_mul
    (oddWeight v i B)
  have h₂ := ((term_ct r hl 2).intervalIntegrable (μ:=MeasureTheory.volume)).const_mul
    (evenWeight v i)
  simp only [sectionOf,fun x => split_probe v i D B z t ht x d (hd x)]
  rw [integral_add ((h₀.add h₁).add h₂) intervalIntegrable_const,integral_add (h₀.add h₁) h₂,
    integral_add h₀ h₁,integral_const,smul_eq_mul,integral_const_mul,integral_const_mul]
  rfl

theorem interior_measure (ht : 0 ≤ t) (hw : w.base.a t=0) :
    sectionOf D B z r t (probe v i) w l u =
      Buried.sectionOf D (fun _ => z) 0 t r (compare v i B t) w.base l u+
      oddWeight v i B*slipIntegral r t w l u 1+evenWeight v i*slipIntegral r t w l u 2 := by
  rw [integrals v i D B z r hl ht 0 (by intro x; simp [hw])]
  simp

end Kasumi.Fan
#print axioms Kasumi.Fan.term_ct
#print axioms Kasumi.Fan.integrals
#print axioms Kasumi.Fan.interior_measure
