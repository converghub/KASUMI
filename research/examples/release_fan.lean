import transmission_run

/-! Strict Lax inequalities for one family of ordered discontinuities.
All fronts use the same characteristic speed function and issue from the
same material point. No restriction on the number of fronts is imposed. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set

def ClassicalFan (c : Trace → ℝ) (fs : List Front) : Prop :=
  ∀ f ∈ fs, f.origin = 0 ∧ Fits f ∧ c f.r < f.d ∧ f.d < c f.l

theorem one_wave {c : Trace → ℝ} {fs : List Front} {a b : Trace} {z : ℝ}
    (hne : a ≠ b) (hj : joined a b fs) (ho : ordered 1 z fs) (hc : ClassicalFan c fs) :
    ∃ f, fs = [f] ∧ f.l = a ∧ f.r = b ∧ f.origin = 0 ∧ Fits f ∧ c b < f.d ∧ f.d < c a := by
  cases fs with
  | nil => exact (hne hj).elim
  | cons f fs =>
    obtain ⟨h₀,hf,hr,hl⟩ := hc f List.mem_cons_self
    cases fs with
    | nil =>
      simp only [joined] at hj
      exact ⟨f,rfl,hj.1.symm,hj.2,h₀,hf,hj.2 ▸ hr,hj.1.symm ▸ hl⟩
    | cons g gs =>
      obtain ⟨h₁,_,_,hg⟩ := hc g (List.mem_cons_of_mem f List.mem_cons_self)
      simp only [joined] at hj
      simp only [ordered,point,h₀,h₁,mul_one,zero_add] at ho
      rw [hj.2.1] at hr
      exact (not_lt_of_ge ho.2.1 (hg.trans hr)).elim

theorem jump_square {f : Front} (hf : Fits f) (hm : f.l.m = f.r.m) :
    f.l.m.rho * (f.l.u - f.r.u)^2 = (f.l.p - f.r.p)*(stretch f.r - stretch f.l) := by
  have hp := hf.force
  rw [momentum,momentum,← hm] at hp
  linear_combination (f.l.m.rho * (f.l.u - f.r.u)) * hf.kin +
    (stretch f.r - stretch f.l) * hp

theorem front_unique {f g : Front} (hf : Fits f) (hg : Fits g) (hl : f.l = g.l)
    (hr : f.r = g.r) (ho : f.origin = g.origin) (hne : stretch f.l ≠ stretch f.r) :
    f = g := by
  have hd : f.d = g.d := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne.symm)
    rw [← hf.kin,hl,hr,hg.kin]
  have hh : f.heat = g.heat := by
    have hw := hf.work
    rw [hl,hr,hd] at hw
    exact add_left_cancel (hw.trans hg.work.symm)
  cases f
  cases g
  simp only [Front.mk.injEq]
  exact ⟨hl,hr,ho,hd,hh⟩

end Kasumi.Release
end
#print axioms Kasumi.Release.one_wave
#print axioms Kasumi.Release.jump_square
#print axioms Kasumi.Release.front_unique
