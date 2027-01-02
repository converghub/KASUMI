import medium_vf_shear

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
open Set Filter
open scoped Topology NNReal

/-! Conservative laws in Cartesian coordinates for a shock in its rest
frame. The third velocity varies across the layer and in the transverse
coordinate y. All fields are independent of the axial coordinate z. -/

variable {M κ : ℝ} (hM : 1 < M) (hκ : 0 < κ)

def balance (t x y z : ℝ) (q fx fy fz : Shear) : Prop :=
  ∃ a b c d, HasDerivAt (fun r => q r x y) a t ∧ HasDerivAt (fun r => fx t r y) b x ∧
    HasDerivAt (fun r => fy t x r) c y ∧ HasDerivAt (fun _ : ℝ => fz t x y) d z ∧
    a + b + c + d = 0

def density (hM : 1 < M) (hκ : 0 < κ) (x : ℝ) := 1 / sp hM hκ x
def normal (hM : 1 < M) (hκ : 0 < κ) (x : ℝ) :=
  gasP M (sp hM hκ x) - κ * dil hM hκ x

def baseE (hM : 1 < M) (hκ : 0 < κ) (x : ℝ) :=
  internalE M (sp hM hκ x) + speed hM hκ x ^ 2/2

def totalE (hM : 1 < M) (hκ : 0 < κ) (w : Shear) : Shear :=
  fun t x y => baseE hM hκ x + w t x y ^ 2/2

structure Conservation (hM : 1 < M) (hκ : 0 < κ) (w : Shear) (t x y z : ℝ) : Prop where
  mass : balance t x y z (fun _ r _ => density hM hκ r)
    (fun _ r _ => density hM hκ r * speed hM hκ r)
    (fun _ _ _ => 0) (fun s r b => density hM hκ r * w s r b)
  momentumX : balance t x y z (fun _ r _ => density hM hκ r * speed hM hκ r)
    (fun _ r _ => density hM hκ r * speed hM hκ r ^ 2 + normal hM hκ r)
    (fun _ _ _ => 0) (fun s r b => density hM hκ r * speed hM hκ r * w s r b)
  momentumY : balance t x y z (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ r _ => normal hM hκ r) (fun _ _ _ => 0)
  momentumZ : balance t x y z (fun s r b => density hM hκ r * w s r b)
    (fun s r b => density hM hκ r * speed hM hκ r * w s r b)
    (fun _ _ _ => 0) (fun s r b => density hM hκ r * w s r b ^ 2 + normal hM hκ r)
  energy : balance t x y z (fun s r b => density hM hκ r * totalE hM hκ w s r b)
    (fun s r b => speed hM hκ r * (density hM hκ r * totalE hM hκ w s r b + normal hM hκ r))
    (fun _ _ _ => 0) (fun s r b => w s r b * (density hM hκ r * totalE hM hκ w s r b +
      normal hM hκ r))

include hM hκ

theorem normal_currents (x : ℝ) :
    density hM hκ x * speed hM hκ x = M ∧
    density hM hκ x * speed hM hκ x ^ 2 + normal hM hκ x = M^2+1/2 ∧
    density hM hκ x * speed hM hκ x * baseE hM hκ x + normal hM hκ x * speed hM hκ x =
      M*(1+M^2/2) := by
  unfold normal dil
  rw [← mul_div_assoc]
  exact currents hM hκ (travel hM hκ x)

theorem conserved {w : Shear} {t x y : ℝ} (hw : Transport (speed hM hκ x) t x y w)
    (z : ℝ) : Conservation hM hκ w t x y z := by
  have j (r) := (normal_currents hM hκ r).1
  have f (r) := (normal_currents hM hκ r).2.1
  have hc (r) : speed hM hκ r * (density hM hκ r * totalE hM hκ w t r y + normal hM hκ r)
      = M * (w t r y ^ 2/2) + M*(1+M^2/2) := by
    calc
      _ = density hM hκ r * speed hM hκ r * (w t r y ^ 2/2) +
          (density hM hκ r * speed hM hκ r * baseE hM hκ r + normal hM hκ r * speed hM hκ r) := by
        unfold totalE
        ring
      _ = _ := by rw [(normal_currents hM hκ r).2.2,j]
  have hg (s) : density hM hκ x * totalE hM hκ w s x y =
      density hM hκ x * (w s x y ^ 2/2) + density hM hκ x * baseE hM hκ x := by
    rw [totalE,mul_add,add_comm]
  obtain ⟨e,ht',hx'⟩ := transport_energy hw
  obtain ⟨d,ht,hx⟩ := hw
  constructor <;> unfold balance <;> dsimp only
  · simp_rw [j]
    exact ⟨_,_,_,_,hasDerivAt_const _ _,hasDerivAt_const _ _,hasDerivAt_const _ _,
      hasDerivAt_const _ _,by ring⟩
  · simp_rw [f]
    exact ⟨_,_,_,_,hasDerivAt_const _ _,hasDerivAt_const _ _,hasDerivAt_const _ _,
      hasDerivAt_const _ _,by ring⟩
  · exact ⟨_,_,_,_,hasDerivAt_const _ _,hasDerivAt_const _ _,hasDerivAt_const _ _,
      hasDerivAt_const _ _,by ring⟩
  · simp_rw [j]
    refine ⟨_,_,_,_,ht.const_mul _,hx.const_mul _,hasDerivAt_const _ _,hasDerivAt_const _ _,?_⟩
    rw [mul_neg,← mul_assoc,j]
    ring
  · simp_rw [hg,hc]
    refine ⟨_,_,_,_,(ht'.const_mul _).add_const _,(hx'.const_mul _).add_const _,
      hasDerivAt_const _ _,hasDerivAt_const _ _,?_⟩
    rw [mul_neg,← mul_assoc,j]
    ring

end Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.normal_currents
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.Shock.conserved
