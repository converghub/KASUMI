import traction_flux

/-! Local one-sided material patches. No regularity or phase condition
is placed on the solid away from the point for the one-sided test.
The upper bound is on the mass of an entire reference level band. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled hiding elastic
open Set MeasureTheory Filter Metric
open scoped Topology

structure Patch (b : Body) (H : Vec → ℝ) (p : Vec) : Prop where
  level : H p = 0
  side : ∃ R : ℝ, 0 < R ∧ ∀ᵐ x ∂b.shear, x ∈ ball p R → H x ≤ 0
  thickness : ∀ r : ℝ, 0 < r → ∃ γ : ℝ, 0 < γ ∧ ∃ d : ℝ, 0 < d ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ d → γ*δ ≤ b.shear.real (strip H p r δ)
  mass : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → b.mass.real (band H δ) ≤ C*δ

variable {m : Motion} {b : Body} {H : Vec → ℝ} {v : Vec → Vec} {c T : ℝ} {p : Vec}

def cut (p : Vec) (r : ℝ) (hr : 0 < r) : ContDiffBump p :=
  ⟨2*r,3*r,by linarith,by linarith⟩

theorem cut_lower {t δ k r : ℝ} (hd : 0 < δ) (hr : 0 < r)
    (hs : ∀ᵐ x ∂b.shear, x ∈ ball p (4*r) → H x ≤ 0)
    (hf : ∀ x ∈ ball p (4*r), ∀ y ∈ ball p (4*r),
      k*t ≤ work (m.F t x) (outer H v y)) (hk : 0 < k*t)
    (hx : ∀ x ∈ b.region, dist (m.pos t x) x < r)
    (hh : ∀ x ∈ b.region, |H (m.pos t x) - H x| ≤ δ/2) :
    ∀ᵐ x ∂b.shear, (strip H p r δ).indicator (fun _ => k*t) x ≤
      deriv (bump δ) (H (m.pos t x)) *
        work (m.F t x) (outer H (fun y => cut p r hr y • v y) (m.pos t x)) := by
  filter_upwards [b.shear_inside,hs] with x hxb hside
  rw [local_work]
  have hm := hx x hxb
  obtain ⟨hl,hu⟩ := abs_le.mp (hh x hxb)
  by_cases hi : x ∈ strip H p r δ
  · rw [indicator_of_mem hi]
    obtain ⟨hi₁,hi₂,hi₃⟩ := hi
    have hxp : dist x p < r := hi₁
    have hyp : dist (m.pos t x) p < 2*r := by linarith [dist_triangle (m.pos t x) x p]
    have hone := (cut p r hr).one_of_mem_closedBall
      (show m.pos t x ∈ closedBall p (cut p r hr).rIn from hyp.le)
    rw [hone,one_mul]
    have hf' := hf x (show dist x p < 4*r by linarith) (m.pos t x)
      (show dist (m.pos t x) p < 4*r by linarith)
    exact hf'.trans (le_mul_of_one_le_left (hk.le.trans hf')
      (core hd (by linarith) (by linarith)))
  rw [indicator_of_not_mem hi]
  by_cases hy : dist (m.pos t x) p < 3*r
  · have hxp : dist x p < 4*r := by linarith [dist_triangle_left x p (m.pos t x),dist_comm x (m.pos t x)]
    have hp := hside hxp
    have hf' := hf x hxp (m.pos t x) (show dist (m.pos t x) p < 4*r by linarith)
    exact mul_nonneg (left hd (by linarith))
      (mul_nonneg (cut p r hr).nonneg (hk.le.trans hf'))
  · rw [(cut p r hr).zero_of_le_dist (show (cut p r hr).rOut ≤ dist (m.pos t x) p
      from le_of_not_gt hy),zero_mul,mul_zero]

theorem small_tests (h : Launch m b c T) (hT : 0 < T) (hv : ContDiff ℝ 1 v)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ a : ℝ → Vec → Vec, m.Accelerating b a t ∧
      (∀ x ∈ b.region, |pair (a t x) (v (m.pos t x))| ≤ e) ∧
      (∀ x ∈ b.region, |m.tension v t x| ≤ e) ∧
      (∀ x ∈ b.region, |m.traction b c v t x| ≤ e) := by
  obtain ⟨a,ha,hz⟩ := startup h hT
  have hc : Continuous (fun z : ℝ × Vec => pair (a z.1 z.2) (v (m.pos z.1 z.2))) :=
    Motion.pair_continuity (ha 0).acc (hv.continuous.comp h.smooth.continuous)
  have he₁ := small (b := b) (F := fun z => pair (a z.1 z.2) (v (m.pos z.1 z.2)))
    (fun x hx => ⟨hc.continuousAt, by simp [hz x hx,pair]⟩) he
  have he₂ := small (b := b) (F := fun z => m.tension v z.1 z.2)
    (fun x _ => ⟨(work_cont h.smooth hv).continuousAt,initial_tension h.start _ _⟩) he
  have he₃ := small (b := b) (F := fun z => m.traction b c v z.1 z.2)
    (fun x _ => ⟨pressure_cont b c h.smooth h.start hv x,initial_traction h.start _ _ _ _⟩) he
  filter_upwards [he₁,he₂,he₃] with t h₁ h₂ h₃
  exact ⟨a,ha t,h₁,h₂,h₃⟩

theorem width_contradiction {C D γ δ k e t : ℝ}
    (ht : 0 < t) (hd : 0 < δ) (hk : 0 < k) (he : 0 < e) (hw : δ = D*t)
    (hs : C * 81 * D * e < γ * k) {U V : ℝ} (hU : γ*δ ≤ U) (hV : V ≤ C*δ)
    (h : U * (k*t) ≤ V * (81*δ*e)) : False := by
  have hlow := mul_le_mul_of_nonneg_right hU (mul_pos hk ht).le
  have hupp := mul_le_mul_of_nonneg_right hV (show 0 ≤ 81*δ*e by positivity)
  have hh := hlow.trans (h.trans hupp)
  have hlt := mul_lt_mul_of_pos_right hs (mul_pos hd ht)
  rw [hw] at hh hlt
  linarith only [hh,hlt]

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.cut_lower
#print axioms Kasumi.FreeBoundary.Traction.small_tests
#print axioms Kasumi.FreeBoundary.Traction.width_contradiction
