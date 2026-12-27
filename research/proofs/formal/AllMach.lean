import HeatSplit
import Passage

/-! Laboratory Mach, upstream shock-relative normal Mach and vorticity
are independent parameters. The Mach prescription is at a chosen
point in space-time, not a uniform Mach bound on a whole flow. -/
noncomputable section
namespace Kasumi.AllMach
open Jump HeatSplit
variable {γ D : ℝ}

def lab2 (γ : ℝ) (a : Gas) := a.ρ*(a.u^2+a.v^2)/(γ*a.p)

theorem normal {t : ℝ} (hg : 1 < γ) (ht : 1 < t) :
    γ * mach γ t * (1 - 1/ratio γ t) = t-1 := by
  have gp : 0 < γ := by linarith
  have tp : 0 < t := by linarith
  have gp' := sub_pos.mpr hg
  unfold mach ratio
  rw [one_div, inv_div]
  field_simp
  ring

/-- For an arbitrary incoming state and admissible relative normal speed,
construct the entire compressive downstream trace. -/
theorem downstream (hg : 1 < γ) (a : Gas) (hx : 1 < a.mn2 γ D) :
    ∃ b : Gas, RH γ D a b ∧ a.p < b.p := by
  let t := press γ (a.mn2 γ D)
  have hg' : 0 < γ := by linarith
  have ht : 1 < t := by
    unfold t press
    rw [one_lt_div (by positivity)]
    linarith only [mul_pos hg' (sub_pos.mpr hx)]
  have ht' := zero_lt_one.trans ht
  let R := ratio γ t
  have hr : 0 < R := density_ratio_pos hg ht'
  have ha := a.density
  have hp := a.pressure
  let b : Gas := ⟨a.ρ*R,a.p*t,D+(a.u-D)/R,a.v,mul_pos ha hr,mul_pos hp ht'⟩
  have hm : a.j D = b.j D := by
    simp only [Gas.j,b,add_sub_cancel_left]
    field_simp
    ring
  have hn : a.j D * (a.u-D) = a.p*(γ*mach γ t) := by
    unfold t
    rw [mach_press hg]
    unfold Gas.j Gas.mn2
    field_simp
    ring
  refine ⟨b,Hugoniot.construct hg hm ?_ rfl ?_,lt_mul_of_one_lt_right hp ht⟩
  · rw [←hm,←sub_eq_zero]
    change a.j D*a.u + a.p - (a.j D*(D+(a.u-D)/R) + a.p*t) = 0
    calc
      _ = a.j D*(a.u-D)*(1-1/R) - a.p*(t-1) := by ring
      _ = 0 := by rw [hn,mul_assoc,normal hg ht,sub_self]
  · simp only [b,mul_div_cancel_left₀ _ ha.ne',mul_div_cancel_left₀ _ hp.ne']
    rfl

def Classified (γ D : ℝ) (a b n : Gas) : Prop :=
  let σ := entropy γ (press γ (a.mn2 γ D))
  0 < physical γ a b σ ∧ numerical γ a b σ = 0 ∧
  e γ n - e γ a = reversible γ a b + physical γ a b σ +
    densityError γ a b n σ + numerical γ a n σ ∧
  (0 < numerical γ a n σ ↔ σ < n.s γ - a.s γ) ∧
  (numerical γ a n σ < 0 ↔ n.s γ - a.s γ < σ) ∧
  (numerical γ a n σ = 0 ↔ n.s γ - a.s γ = σ)

theorem classify (hg : 1 < γ) {a b : Gas} (h : RH γ D a b) (hp : a.p < b.p)
    (n : Gas) : Classified γ D a b n := by
  obtain ⟨hs,hz,he,_⟩ := shock_split hg h hp n
  exact ⟨hs,hz,he,sign hg a n⟩

/-- M is the total lab Mach of the incoming trace at time t. N is
the shock-relative normal Mach there. w is any signed upstream curl.
The physical entropy jump is independent of M and w for fixed N. -/
theorem crossing (hg : 1 < γ) {M N : ℝ} (hm : 0 ≤ M) (hn : 1 < N) (w t : ℝ) :
    ∃ (a b : Gas) (D : ℝ) (F : ℝ → ℝ),
      Real.sqrt (lab2 γ a) = M ∧ Real.sqrt (a.mn2 γ D) = N ∧
      RH γ D a b ∧ a.p < b.p ∧ 0 < a.j D ∧ Differentiable ℝ F ∧
      (let A := Passage.field a 1 F
       let B := Passage.field b (b.ρ/a.ρ) F
       A (D*t) t = a ∧ B (D*t) t = b ∧
       Passage.curl A (D*t) t = w ∧ Passage.curl B (D*t) t = b.ρ/a.ρ * w ∧
       (∀ x s, Passage.Euler γ A x s ∧ Passage.Euler γ B x s) ∧
       (∀ s, RH γ D (A (D*s) s) (B (D*s) s)) ∧
       ∀ s, (B (D*s) s).s γ - (A (D*s) s).s γ = entropy γ (press γ (N^2))) ∧
      ∀ n, Classified γ D a b n := by
  have hp := zero_lt_one.trans hg
  have hN := zero_lt_one.trans hn
  let a : Gas := ⟨γ,1,M,0,hp,zero_lt_one⟩
  let D := M-N
  have hl : lab2 γ a = M^2 := by simp [lab2,a,hp.ne']
  have hx : a.mn2 γ D = N^2 := by simp [Gas.mn2,a,D,hp.ne']
  obtain ⟨b,h,hb⟩ := downstream hg a (D:=D) (by rw [hx];nlinarith only [hn])
  obtain ⟨F,hF,ha,hc,hw,hv⟩ := Passage.realize hg h hb t w
  refine ⟨a,b,D,F,by rw [hl,Real.sqrt_sq hm],by rw [hx,Real.sqrt_sq hN.le],h,hb,
    ?_,hF,⟨ha,hc,hw,hv,fun x s => (Passage.solution hg h hb hF s).1 x,
      Passage.front hg h hb F,?_⟩,classify hg h hb⟩
  · simpa [Gas.j,a,D] using mul_pos hp hN
  · intro s
    rw [←hx]
    exact (Passage.solution hg h hb hF s).2.2.2.2.2.1

end Kasumi.AllMach
#print axioms Kasumi.AllMach.normal
#print axioms Kasumi.AllMach.downstream
#print axioms Kasumi.AllMach.classify
#print axioms Kasumi.AllMach.crossing
