import SimplexTraceProducts

/-! Integer Bernstein expansion of the entire corrected face trace
including the RT increment. Its signs and bounds are independent of
the residual of the local polynomial solve. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {σ s t : ℝ} {n : ℕ}

def faceNet2 (e : Labels Plane) (V : PairData Plane) (J : Corners Plane ℤ) (c : ℤ) :=
  traceNet c (flipInt (side2 (localInt J e))) (traceTerms2 e V J)

def faceNet3 (e : Labels Space) (V : PairData Space) (J : Corners Space ℤ) (c : ℤ) :=
  traceNet c (flipInt (side3 (localInt J e))) (traceTerms3 e V J)

theorem area_net2 {F u : Field Plane} {V : PairData Plane} {J : Corners Plane ℤ}
    (hF : ∀ i, Poly 2 (F i)) (hJ : Scaled F J s)
    (hu : ∀ i, Poly 2 (u i)) (hV : DoubleData u V t)
    (e : Labels Plane) (x : Pt Plane) :
    traceBlend (traceTerms2 e V J) x =
      s * (2*t) * area2 (localJac F e x) (point u (remap e x)) := by
  rw [expand_trace2,area_terms2 hF,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [face_powers2,trace_contraction hu hV,mul_left_comm (s*(2*t))]
  exact congrArg (bary r x * ·) (rotated_component hJ e r
    (v := point u (remap e x)) (w := fun i => 2*t*u i (remap e x)) (t := 2*t) (fun _ => rfl))

theorem area_net3 {F u : Field Space} {V : PairData Space} {J : Corners Space ℤ}
    (hF : ∀ i, Poly 2 (F i)) (hJ : Scaled F J s)
    (hu : ∀ i, Poly 2 (u i)) (hV : DoubleData u V t)
    (e : Labels Space) (x : Pt Space) :
    traceBlend (traceTerms3 e V J) x =
      s^2 * (2*t) * area3 (localJac F e x) (point u (remap e x)) := by
  rw [expand_trace3,area_terms3 hF,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [face_powers3,trace_contraction hu hV,mul_left_comm (s^2*(2*t))]
  exact congrArg (bary r.1 x * bary r.2 x * ·) (products_component hJ e r
    (v := point u (remap e x)) (w := fun i => 2*t*u i (remap e x)) (t := 2*t) (fun _ => rfl))

theorem normal_net2 {F u : Field Plane} {V : PairData Plane} {J : Corners Plane ℤ}
    (hF : ∀ i, Poly 2 (F i)) (hs : 0 < s) (hJ : Scaled F J s)
    (hu : ∀ i, Poly 2 (u i)) (hV : DoubleData u V t)
    (e : Labels Plane) (hσ : σ = 1 ∨ σ = -1) (hp : 0 < σ * det2 F (knot (e none)))
    (δ : Side Plane → ℝ) (b : Index Plane n → ℝ)
    {c : ℤ} (hc : (c : ℝ) = 2*fact 3*s*t*(fact 1*δ (e (some 1))))
    {x : Pt Plane} (hx : OnFace (some 1) x) :
    traceBlend (faceNet2 e V J c) x = 2*fact 3*s*t*
      normal (updated (applyMatrix (fun i j y => σ * adj2 F i j y) u) δ b)
        (e (some 1)) (remap e x) := by
  rw [faceNet2,trace_net,side2_flip hs hJ hF,area_net2 hF hJ hu hV,
    normal_updated _ _ _ (remap_face e hx),outward2 hF e hσ hp,hc]
  simp only [Fintype.card_fin,show (2:ℕ)-1 = 1 from rfl]
  ring

theorem normal_net3 {F u : Field Space} {V : PairData Space} {J : Corners Space ℤ}
    (hF : ∀ i, Poly 2 (F i)) (hs : 0 < s) (hJ : Scaled F J s)
    (hu : ∀ i, Poly 2 (u i)) (hV : DoubleData u V t)
    (e : Labels Space) (hσ : σ = 1 ∨ σ = -1) (hp : 0 < σ * det3 F (knot (e none)))
    (δ : Side Space → ℝ) (b : Index Space n → ℝ)
    {c : ℤ} (hc : (c : ℝ) = 2*fact 4*s^2*t*(fact 2*δ (e (some 2))))
    {x : Pt Space} (hx : OnFace (some 2) x) :
    traceBlend (faceNet3 e V J c) x = 2*fact 4*s^2*t*
      normal (updated (applyMatrix (fun i j y => σ * adj3 F i j y) u) δ b)
        (e (some 2)) (remap e x) := by
  rw [faceNet3,trace_net,side3_flip hs hJ hF,area_net3 hF hJ hu hV,
    normal_updated _ _ _ (remap_face e hx),outward3 hF e hσ hp,hc]
  simp only [Fintype.card_fin,show (3:ℕ)-1 = 2 from rfl]
  ring

end Kasumi.Simplex

#print axioms Kasumi.Simplex.area_net2
#print axioms Kasumi.Simplex.area_net3
#print axioms Kasumi.Simplex.normal_net2
#print axioms Kasumi.Simplex.normal_net3
