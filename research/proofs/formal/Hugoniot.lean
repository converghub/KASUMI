import Jump

/-! Algebra of a moving Euler discontinuity in local normal and
tangential coordinates. The velocity jump is eliminated without
dividing by a speed until a nontrivial pressure jump is assumed. -/
noncomputable section
namespace Kasumi.Hugoniot
open Kasumi.Jump

variable {γ D : ℝ} {a b : Gas}

def coef (γ p q : ℝ) := (γ + 1)*p + (γ - 1)*q

theorem ratio_iff (hg : 1 < γ) :
    b.ρ / a.ρ = ratio γ (b.p / a.p) ↔
    coef γ a.p b.p * b.ρ = coef γ b.p a.p * a.ρ := by
  have hr := a.density
  have hp := a.pressure
  have hq := b.pressure
  have hg' : 0 < γ - 1 := sub_pos.mpr hg
  have hγ : 0 < γ := by linarith only [hg]
  have hn : 0 < (γ-1)*(b.p / a.p) + (γ+1) := by positivity
  unfold ratio coef
  rw [div_eq_div_iff hr.ne' hn.ne']
  field_simp
  constructor <;> intro hi <;> linarith only [hi]

theorem work_expand (hg : 1 < γ) (x : Gas) (d : ℝ) :
    2*(γ-1)*x.work γ d =
      2*x.p*(x.u-d) + (γ-1)*(x.j d*(x.u^2+x.v^2)+2*x.p*x.u) := by
  unfold Gas.work Gas.E Gas.j
  have hz := (sub_pos.mpr hg).ne'
  field_simp
  ring

/-- The normal momentum jump cancels the kinetic work. -/
theorem work_iff (hg : 1 < γ) (hm : a.j D = b.j D)
    (hn : a.j D * a.u + a.p = b.j D * b.u + b.p) (ht : a.v = b.v) :
    a.work γ D = b.work γ D ↔
      coef γ a.p b.p * (a.u-D) = coef γ b.p a.p * (b.u-D) := by
  have h : 0 < 2*(γ-1) := mul_pos (by norm_num) (sub_pos.mpr hg)
  rw [← mul_right_inj' h.ne',work_expand hg,work_expand hg,hm,ht]
  rw [hm] at hn
  have e := congrArg (fun z => (γ-1)*(a.u+b.u)*z) hn
  dsimp only at e
  unfold coef
  constructor <;> intro hi <;> linarith only [hi,e]

theorem mass_nonzero (hm : a.j D = b.j D)
    (hn : a.j D * a.u + a.p = b.j D * b.u + b.p) (hp : a.p < b.p) :
    a.j D ≠ 0 := by
  intro hz
  rw [← hm,hz,zero_mul,zero_mul,zero_add,zero_add] at hn
  exact hp.ne hn

theorem incoming_mach (hg : 1 < γ) (hm : a.j D = b.j D)
    (hn : a.j D * a.u + a.p = b.j D * b.u + b.p) (hp : a.p < b.p)
    (he : coef γ a.p b.p * (a.u-D) = coef γ b.p a.p * (b.u-D)) :
    a.mn2 γ D = mach γ (b.p/a.p) := by
  rw [← hm] at hn
  have nh : a.j D*(a.u-b.u) = b.p-a.p := by linarith only [hn]
  have eq : 2*a.j D*(a.u-D) = coef γ b.p a.p := by
    apply mul_left_cancel₀ (sub_pos.mpr hp).ne'
    calc
      _ = a.j D*((coef γ b.p a.p - coef γ a.p b.p)*(a.u-D)) := by unfold coef; ring
      _ = a.j D*(a.u-b.u)*coef γ b.p a.p := by rw [sub_mul,he]; ring
      _ = _ := by rw [nh]
  have hγ : 0 < γ := by linarith only [hg]
  have ha := a.pressure
  unfold Gas.mn2 mach
  unfold Gas.j coef at eq
  field_simp
  rw [← eq]
  ring

theorem derive (hg : 1 < γ) (h : RH γ D a b) (hp : a.p < b.p) :
    a.j D ≠ 0 ∧ a.v = b.v ∧ b.ρ / a.ρ = ratio γ (b.p / a.p) ∧
      a.mn2 γ D = mach γ (b.p / a.p) := by
  have nz := mass_nonzero h.mass h.normal hp
  have ht : a.v = b.v := mul_left_cancel₀ nz (by rw [h.tangent,h.mass])
  have he := (work_iff hg h.mass h.normal ht).mp h.energy
  refine ⟨nz,ht,(ratio_iff hg).mpr ?_,incoming_mach hg h.mass h.normal hp he⟩
  apply mul_right_cancel₀ nz
  calc
    _ = coef γ a.p b.p * (a.u-D) * a.ρ * b.ρ := by unfold Gas.j; ring
    _ = coef γ b.p a.p * a.ρ * b.j D := by rw [he]; unfold Gas.j; ring
    _ = _ := by rw [h.mass]

theorem construct (hg : 1 < γ) (hm : a.j D = b.j D)
    (hn : a.j D * a.u + a.p = b.j D * b.u + b.p) (ht : a.v = b.v)
    (hr : b.ρ / a.ρ = ratio γ (b.p / a.p)) : RH γ D a b := by
  refine ⟨hm,hn,by rw [hm,ht],(work_iff hg hm hn ht).mpr ?_⟩
  have he := (ratio_iff hg).mp hr
  apply mul_right_cancel₀ (mul_pos a.density b.density).ne'
  calc
    _ = coef γ a.p b.p * b.ρ * a.j D := by unfold Gas.j; ring
    _ = _ := by rw [he,hm]; unfold Gas.j; ring

end Kasumi.Hugoniot
#print axioms Kasumi.Hugoniot.ratio_iff
#print axioms Kasumi.Hugoniot.work_expand
#print axioms Kasumi.Hugoniot.work_iff
#print axioms Kasumi.Hugoniot.mass_nonzero
#print axioms Kasumi.Hugoniot.incoming_mach
#print axioms Kasumi.Hugoniot.derive
#print axioms Kasumi.Hugoniot.construct
