import ImpactSecondPhysical

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! There is no hidden transverse boundary. With equal traces of the
two tests, the remaining interface functional is an integral of the
friction power divided by the common temperature at the slip plane. -/

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)
  (φ : Bool → Scalar)

def contact (a e : ℝ) (l r : Line) (A : Fluid) (u : ℝ) :=
  ∫ p in footprint a e, let z := chart l r ((2 : Slot).insertNth 1 p)
    width l r (p 0) * φ false z * (Contact.slip (joint d A u i z) / (3 * baseTemp A))

def interfaceOn (a e : ℝ) : Ribbon → ℝ
  | .gas _ => 0
  | .liquid l r A u => contact d i φ a e l r A u
  | .solid .. => 0
  | .join L R _ _ => interfaceOn a e L + interfaceOn a e R

def halfOn (ψ : Scalar) (a e : ℝ) : Ribbon → ℝ
  | .gas _ => 0
  | .liquid l r A _ => jointSource d A a e l r ψ
  | .solid .. => 0
  | .join L R _ _ => halfOn ψ a e L + halfOn ψ a e R

def interfaceProduction := timeline w (interfaceOn d i φ)

theorem full_contact (a e : ℝ) (T : Ribbon) (hc : Joined φ) :
    halfOn d (φ false ∘ lip false) a e T + halfOn d (φ true ∘ lip true) a e T =
      interfaceOn d i φ a e T := by
  induction T with
  | gas => simp only [halfOn,interfaceOn,add_zero]
  | solid => simp only [halfOn,interfaceOn,add_zero]
  | liquid l r A u => exact joint_total d A u i a e l r hc
  | join L R _ _ h k =>
    simp only [halfOn,interfaceOn]
    linear_combination h + k

theorem reflected_slip (a e : ℝ) (ψ : Scalar) : (reflected w b a e).slip ψ = 0 := by
  unfold reflected
  split <;> simp [gas,beside]

theorem run_slip (ψ : Scalar) :
    (run d w b i).slip ψ = timeline w (halfOn d ψ) := by
  simp only [run,across,early,middle,late,beside,Pi.add_apply,timeline,
    waiting,crossing,coupled,halfOn,support,travel,moving,reflected_slip]
  unfold incoming pool backing transit rebound driven returnFlow
  split <;> simp only [beside,gas,liquid,solid,cell,Pi.add_apply,Pi.zero_apply,
    halfOn,add_zero,zero_add]

theorem trace_sum (hc : Joined φ) :
    (run d w false i).slip (φ false ∘ lip false) +
      (run d w true i).slip (φ true ∘ lip true) = interfaceProduction d w i φ := by
  rw [run_slip,run_slip,interfaceProduction]
  unfold timeline
  linear_combination full_contact d i φ w.start 0 (waiting w) hc +
    full_contact d i φ 0 S.arrive (crossing w) hc +
    full_contact d i φ S.arrive w.finish (coupled w) hc

theorem half_nonneg {a e : ℝ} {T : Ribbon} (h : Valid d a e T) {ψ : Scalar}
    (hn : ∀ z, 0 ≤ ψ z) : 0 ≤ halfOn d ψ a e T := by
  induction T with
  | gas => exact le_rfl
  | solid => exact le_rfl
  | liquid _ _ A _ => exact mul_nonneg (share_pos d A).le (area_nonneg h hn)
  | join _ _ _ _ hl hr =>
    rw [Valid] at h
    exact add_nonneg (hl h.1) (hr h.2.1)

theorem interface_nonneg (ho : S.Oriented) (hn : Nonexpanding S) (hc : Joined φ)
    (hφ : ∀ b z, 0 ≤ φ b z) : 0 ≤ interfaceProduction d w i φ := by
  have h (b : Bool) : 0 ≤ (run d w b i).slip (φ b ∘ lip b) := by
    rw [run_slip,timeline]
    have hp (z : X) : 0 ≤ (φ b ∘ lip b) z := hφ b _
    exact add_nonneg (add_nonneg (half_nonneg d (waiting_valid d w) hp)
      (half_nonneg d (crossing_valid d w) hp)) (half_nonneg d (coupled_valid d w ho hn) hp)
  rw [←trace_sum d w i φ hc]
  exact add_nonneg (h false) (h true)

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.full_contact
#print axioms Kasumi.Impact.Film.Second.reflected_slip
#print axioms Kasumi.Impact.Film.Second.run_slip
#print axioms Kasumi.Impact.Film.Second.trace_sum
#print axioms Kasumi.Impact.Film.Second.half_nonneg
#print axioms Kasumi.Impact.Film.Second.interface_nonneg
