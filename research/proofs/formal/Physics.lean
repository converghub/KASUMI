import Hugoniot
import ShockEntropy

/-!
An admissible crossing uses the low pressure state first, regardless
of the sign of its velocity in the observer's laboratory. The formula
uses only the normal velocity relative to the moving shock.
-/
noncomputable section
namespace Kasumi.Physics
open Jump Real
variable {a b : Gas} {γ D : ℝ}

theorem strength (hg : 1 < γ) (h : RH γ D a b) (hp : a.p < b.p) :
    1 < a.mn2 γ D ∧ b.mn2 γ D < 1 ∧
    press γ (a.mn2 γ D) = b.p/a.p ∧ a.v=b.v := by
  obtain ⟨_,hv,hr,hm⟩ := Hugoniot.derive hg h hp
  have hγ : 0 < γ := by linarith only [hg]
  have ha := a.pressure
  have hb := b.pressure
  have h1 : a.j D * (a.u-D) = Hugoniot.coef γ b.p a.p / 2 := by
    have hu := hm
    unfold Gas.mn2 mach at hu
    field_simp at hu
    unfold Gas.j Hugoniot.coef
    apply mul_right_cancel₀ (mul_pos hγ ha).ne'
    linarith only [hu]
  refine ⟨?_,?_,hm ▸ ?_,hv⟩
  · rw [hm,mach]
    have h0 := (one_lt_div ha).mpr hp
    rw [lt_div_iff₀ (by positivity)]
    linarith only [mul_pos (show 0 < γ+1 by positivity) (sub_pos.mpr h0)]
  · have h2 : b.j D * (b.u-D) = Hugoniot.coef γ a.p b.p / 2 := by
      rw [← h.mass]
      have hs := h.normal
      rw [← h.mass] at hs
      unfold Hugoniot.coef at h1 ⊢
      linarith only [h1,hs]
    unfold Gas.mn2
    rw [div_lt_iff₀ (by positivity)]
    unfold Gas.j Hugoniot.coef at h2
    linarith only [h2,mul_pos (show 0 < γ+1 by positivity) (sub_pos.mpr hp)]
  · exact press_mach hg

theorem shock (hg : 1 < γ) (h : RH γ D a b) (hp : a.p < b.p) :
    b.s γ - a.s γ = entropy γ (b.p/a.p) := by
  have hr := (Hugoniot.derive hg h hp).2.2.1
  rw [entropy,←hr,log_div b.pressure.ne' a.pressure.ne',
      log_div b.density.ne' a.density.ne',Gas.s,Gas.s]
  ring

theorem exact (hg : 1 < γ) (h : RH γ D a b) (hp : a.p < b.p) :
    b.s γ - a.s γ = entropy γ (press γ (a.mn2 γ D)) ∧
    0 < |a.j D| * (b.s γ - a.s γ) := by
  refine ⟨?_,?_⟩
  · rw [(strength hg h hp).2.2.1,shock hg h hp]
  rw [shock hg h hp]
  exact mul_pos (abs_pos.mpr (Hugoniot.derive hg h hp).1)
    (ShockEntropy.positive hg ((one_lt_div a.pressure).mpr hp))

/-- Zero mass flux permits arbitrary slip and entropy jumps, but
there is no entropy production across the material interface. -/
theorem contact (h : RH γ D a b) (hz : a.j D = 0) :
    a.p = b.p ∧ a.u = D ∧ b.u = D ∧
      b.j D * b.s γ - a.j D * a.s γ = 0 := by
  have hb := h.mass.symm.trans hz
  have hm := h.normal
  rw [hz,hb] at hm
  refine ⟨by simpa using hm,?_,?_,by rw [hz,hb];ring⟩
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left a.density.ne')
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left b.density.ne')

theorem no_shock (hg : 1 < γ) (h : RH γ D a b) (hsub : a.mn2 γ D ≤ 1) :
    ¬ a.p < b.p := fun hp => (not_lt.mpr hsub) (strength hg h hp).1

/-- The Mach number of the material in a fixed frame can be arbitrarily
small, including zero, for the same irreversible crossing. -/
def boost (d : ℝ) (s : Gas) : Gas := {s with u := s.u+d}

theorem invariant (hg : 1 < γ) (h : RH γ D a b) (hp : a.p < b.p) (d : ℝ) :
    RH γ (D+d) (boost d a) (boost d b) ∧
    (boost d a).mn2 γ (D+d) = a.mn2 γ D ∧
    (boost d b).s γ - (boost d a).s γ = b.s γ - a.s γ := by
  have move (c : Gas) : (boost d c).j (D+d) = c.j D := by
    simp [boost, Gas.j]
  obtain ⟨_,hv,hr,_⟩ := Hugoniot.derive hg h hp
  refine ⟨Hugoniot.construct hg ?_ ?_ hv hr,by simp [Gas.mn2,boost],rfl⟩
  · rw [move,move,h.mass]
  · rw [move,move]
    change a.j D * (a.u+d) + a.p = b.j D * (b.u+d) + b.p
    have hn := h.normal
    rw [h.mass] at hn ⊢
    linarith only [hn]

end Kasumi.Physics
#print axioms Kasumi.Physics.strength
#print axioms Kasumi.Physics.shock
#print axioms Kasumi.Physics.exact
#print axioms Kasumi.Physics.contact
#print axioms Kasumi.Physics.no_shock
#print axioms Kasumi.Physics.invariant
