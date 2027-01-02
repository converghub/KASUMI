import medium_acc_state

/-! Material coordinate y starts at the left end of each layer. The liquid
has length L and the bar unit reference length. Pressure is compressive
positive and the first Piola stress is tensile positive. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Driven.Bar
open Set

def q (b t : ℝ) := b*t^2
def speed (b t : ℝ) := 2*b*t
def water (b t y : ℝ) := q b t + y
def pressure (b P ρl t y : ℝ) := P*t^4 - 2*b*ρl*y
def solid (b L t y : ℝ) := L+y + q b t*(1-y)
def velocity (b t y : ℝ) := speed b t*(1-y)
def preload (b L ρl ρs y : ℝ) := 2*b*(ρl*L + ρs*(y-y^2/2))
def stress (b L ρl ρs k : ℝ) (d : Fin 4 → ℝ) (t y : ℝ) :=
  preload b L ρl ρs y - k*(q b t)^2 - ∑ i, d i*(speed b t)^4

def energy (b L ρl ρs k t y : ℝ) :=
  ρs*(velocity b t y)^2/2 + k*(q b t)^3/3 - preload b L ρl ρs y * q b t

structure LiquidAt (b P ρl t y : ℝ) : Prop where
  jacobian : HasDerivAt (water b t) 1 y
  flow : HasDerivAt (fun s => water b s y) (speed b t) t
  acceleration : HasDerivAt (speed b) (2*b) t
  positive : 0 < pressure b P ρl t y
  momentum : HasDerivAt (pressure b P ρl t) (-(ρl*(2*b))) y
  mechanical : ∃ r, HasDerivAt (fun s => ρl*(speed b s)^2/2) r t ∧
    HasDerivAt (fun u => pressure b P ρl t u * speed b t) (-r) y

structure SolidAt (b L ρl ρs k : ℝ) (d : Fin 4 → ℝ) (t y : ℝ) : Prop where
  jacobian : HasDerivAt (solid b L t) (1-q b t) y
  flow : HasDerivAt (fun s => solid b L s y) (velocity b t y) t
  acceleration : HasDerivAt (fun s => velocity b s y) (2*b*(1-y)) t
  strainRate : HasDerivAt (velocity b t) (-speed b t) y
  momentum : HasDerivAt (stress b L ρl ρs k d t) (ρs*(2*b*(1-y))) y
  mechanical : ∃ r, HasDerivAt (fun s => energy b L ρl ρs k s y) r t ∧
    HasDerivAt (fun u => stress b L ρl ρs k d t u * velocity b t u)
      (r + ∑ i, d i*(speed b t)^5) y

variable {b P L ρl ρs k t y : ℝ} {d : Fin 4 → ℝ}

theorem q_rate (b t : ℝ) : HasDerivAt (q b) (speed b t) t := by
  exact (((hasDerivAt_id' t).pow 2).const_mul b).congr_deriv (by norm_num [speed]; ring)

theorem speed_rate (b t : ℝ) : HasDerivAt (speed b) (2*b) t := by
  exact ((hasDerivAt_id' t).const_mul (2*b)).congr_deriv (by ring)

theorem liquid_at (hb : 0 < b) (hl : 0 < ρl) (hp : 0 < P*t^4-2*b*ρl*L)
    (hy : y ∈ Icc 0 L) : LiquidAt b P ρl t y := by
  have hm : HasDerivAt (pressure b P ρl t) (-(ρl*(2*b))) y :=
    (((hasDerivAt_id' y).const_mul (2*b*ρl)).const_sub (P*t^4)).congr_deriv (by ring)
  refine ⟨(hasDerivAt_id' y).const_add _,(q_rate b t).add_const _,speed_rate b t,?_,hm,?_⟩
  · exact lt_of_lt_of_le hp (sub_le_sub_left
      (mul_le_mul_of_nonneg_left hy.2 (by positivity)) _)
  · refine ⟨_,(((speed_rate b t).pow 2).const_mul ρl).div_const 2,?_⟩
    exact (hm.mul_const _).congr_deriv (by norm_num; ring)

theorem solid_at (b L ρl ρs k : ℝ) (d : Fin 4 → ℝ) (t y : ℝ) :
    SolidAt b L ρl ρs k d t y := by
  have hy := hasDerivAt_id' y
  have hv : HasDerivAt (velocity b t) (-speed b t) y :=
    ((hy.const_sub 1).const_mul (speed b t)).congr_deriv (by ring)
  have ha : HasDerivAt (fun s => velocity b s y) (2*b*(1-y)) t :=
    (speed_rate b t).mul_const _
  have hw := (((hy.sub ((hy.pow 2).div_const 2)).const_mul ρs).const_add (ρl*L)).const_mul (2*b)
  have hm : HasDerivAt (stress b L ρl ρs k d t) (ρs*(2*b*(1-y))) y :=
    ((hw.sub_const (k*(q b t)^2)).sub_const (∑ i, d i*(speed b t)^4)).congr_deriv
      (by norm_num; ring)
  refine ⟨?_,((q_rate b t).mul_const (1-y)).const_add (L+y),ha,hv,hm,?_⟩
  · exact ((hy.const_add L).add ((hy.const_sub 1).const_mul (q b t))).congr_deriv (by ring)
  · have h := ((((ha.pow 2).const_mul ρs).div_const 2).add
      ((((q_rate b t).pow 3).const_mul k).div_const 3)).sub
      ((q_rate b t).const_mul (preload b L ρl ρs y))
    refine ⟨_,h,(hm.mul hv).congr_deriv ?_⟩
    have hs : (∑ i, d i*(speed b t)^5) = (∑ i, d i*(speed b t)^4)*speed b t := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]
    norm_num [stress,velocity]
    ring

end Kasumi.FreeBoundary.Medium.Driven.Bar
end
#print axioms Kasumi.FreeBoundary.Medium.Driven.Bar.q_rate
#print axioms Kasumi.FreeBoundary.Medium.Driven.Bar.speed_rate
#print axioms Kasumi.FreeBoundary.Medium.Driven.Bar.liquid_at
#print axioms Kasumi.FreeBoundary.Medium.Driven.Bar.solid_at
