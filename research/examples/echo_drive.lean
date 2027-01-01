import echo_fields
import echo_clock
import bath_cycle

noncomputable section
namespace Kasumi.Echo
open Set MeasureTheory
open Kasumi.Bath


/-- The stress source is inside the solid. Its positive wave takes
one fifth of the time horizon to reach the water. -/
def lag : ℝ := 1/5

structure Program where
  base : Signal
  top : ∀ s, base.a s ≤ 3
  gain : ℝ
  enabled : gain ∈ slab

def boost (d : Program) (w : History) (t : ℝ) :=
  d.gain * clip t * trial w t

theorem boost_bounds (d : Program) (w : History) (t : ℝ) : boost d w t ∈ slab := by
  have hm := clipped t
  have hv : trial w t ∈ slab := clipped _
  exact ⟨mul_nonneg (mul_nonneg d.enabled.1 hm.1) hv.1,
    (mul_le_of_le_one_left hv.1 ((mul_le_of_le_one_left hm.1 d.enabled.2).trans hm.2)).trans hv.2⟩

theorem boost_cont (d : Program) (w : History) : Continuous (boost d w) :=
  (continuous_const.mul (continuous_const.max (continuous_const.min continuous_id))).mul (trial_cont w)

def signal (d : Program) (w : History) : Signal where
  a s := d.base.a s + boost d w (s-lag)
  cont := d.base.cont.add ((boost_cont d w).comp (continuous_id.sub continuous_const))
  range s := by
    have hb := boost_bounds d w (s-lag)
    constructor <;> linarith only [hb.1,hb.2,(d.base.range s).1,d.top s]

def power (d : Program) (w : History) (t : ℝ) :=
  offset * boost d w t * velocity ((signal d w).a (t+lag)) (ret d.base t (-lag))

def spent (d : Program) (w : History) (t : ℝ) := ∫ s in (0:ℝ)..t, power d w s

def input (d : Program) (w : History) (t : ℝ) := shock (signal d w) t - spent d w t

theorem boost_zero (d : Program) (w : History) {s : ℝ} (hs : s ≤ 0) : boost d w s = 0 := by
  have hc : clip s = 0 := max_eq_left (le_trans (min_le_right _ _) hs)
  simp [boost,hc]

theorem echo_range {a : ℝ} (ha : a ∈ Icc (2:ℝ) 4) : echo a ∈ Icc (0:ℝ) 1 := by
  have hz : 0 < 1+2*a := by linarith only [ha.1]
  exact ⟨div_nonneg (by linarith only [ha.1]) hz.le,
    (div_le_iff₀ hz).mpr (by linarith only [ha.1])⟩

theorem echo_cont (a : Signal) : Continuous (fun r => echo (a.a r)) :=
  a.cont.div (continuous_const.add (continuous_const.mul a.cont))
    (fun r => by linarith only [(a.range r).1])

theorem power_cont (d : Program) (w : History) : Continuous (power d w) := by
  have hret : Continuous (fun t => ret d.base t (-lag)) :=
    (echo_cont d.base).comp ((foot_cont d.base (by norm_num : (0:ℝ) ≤ 2)).comp
      (continuous_id.add continuous_const))
  exact (continuous_const.mul (boost_cont d w)).mul ((continuous_const.mul
    (((signal d w).cont.comp (continuous_id.add continuous_const)).add hret)).div_const _)

end Kasumi.Echo
end
#print axioms Kasumi.Echo.boost_bounds
#print axioms Kasumi.Echo.boost_cont
#print axioms Kasumi.Echo.boost_zero
#print axioms Kasumi.Echo.echo_range
#print axioms Kasumi.Echo.echo_cont
#print axioms Kasumi.Echo.power_cont
