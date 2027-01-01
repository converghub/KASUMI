import bath_certificate
import bath_piston
import bath_shape

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Kasumi.Release
variable {d : Branch} {p q : ℝ → ℝ} {u v : Flow} {β r e D M t : ℝ}

theorem shifted_error (h : Piston d β q u) (hp : Continuous p)
    (hc : ∀ i, Box 0 1 1 (v i)) (hd : ∀ s ∈ slab, |q s - p s| ≤ D)
    (hm : Near u v M) (ht : t ∈ slab) (P : Coupled.Vec) :
    let U := advanced d u (shift q t) t P
    let V := advanced d v (shift p t) t P
    |U 0 - V 0| ≤ t*D ∧ |U 1 - V 1| ≤ t*M ∧ U 2 = V 2 := by
  have hs : |shift q t - shift p t| ≤ t*D := by
    simpa only [shift,sub_zero] using integral_error ht.1
      (h.cont.intervalIntegrable 0 t (μ := volume)) (hp.intervalIntegrable 0 t)
      (fun s hx => hd s ⟨hx.1,hx.2.trans ht.2⟩)
  have ha : |shape (P 0)| ≤ 1 :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hx : |axis d (shift q t) t (P 0) - axis d (shift p t) t (P 0)| ≤ t*D := by
    rw [axis,axis,add_sub_add_left_eq_sub,← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans hs
  refine ⟨?_,?_,?_⟩
  · simpa [advanced,Transmission.layered,Pi.single_apply] using hx
  · simpa [advanced,placement,Transmission.layered,Pi.single_apply] using
      motion_error d h.rays.solves.cont hc hm ht P
  · simp [advanced,Transmission.layered,Pi.single_apply]

theorem bath_error (hβ : β ∈ slab) (h : Piston d β q u)
    (hs : ∀ s ∈ slab, p s ∈ slab) (hc : ∀ i, Box 0 1 1 (v i)) (hv : Controlled v 1)
    (hd : ∀ s ∈ slab, |q s - p s| ≤ D) (hm : Near u v M) (ht : t ∈ slab) :
    |(∫ s in (0:ℝ)..t, 2 * pressureInc d q u s * q s) - kinetic p t| ≤ D ∧
    |remaining d q u t - remaining d p v t| ≤ D+6*M ∧
    |pressureInc d q u t - pressureInc d p v t| ≤ (D+6*M)/16 ∧
    |relaxation d β q u t - relaxation d β p v t| ≤ 3*(M+D/6)/16 := by
  have hn := (net_diff (shockInput d) (cycle_range h ht) (hs t ht)).trans (hd t ht)
  have hu := solution_bound (mix_range d) hβ (packet_fits _) h.rays
  have hh : |remaining d q u t - remaining d p v t| ≤ D+6*M := by
    rw [remaining,remaining,heatIn,heatIn,sub_sub_sub_comm,add_sub_add_right_eq_sub]
    exact (abs_sub _ _).trans (add_le_add hn (energy_error h.rays.solves.cont hc hu hv hm ht))
  refine ⟨?_,hh,?_,?_⟩
  · rw [pressure_work hβ h ht]
    rwa [net,net,sub_sub_sub_cancel_left,abs_sub_comm] at hn
  · rw [pressureInc,pressureInc,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<16)]
    exact div_le_div_of_nonneg_right hh (by norm_num)
  · have ha := (clip_error 0 _ _).trans hh
    rw [relaxation,relaxation,rateK,rateK,← sub_div,add_sub_add_left_eq_sub,← mul_sub,
      abs_div,abs_mul,abs_of_nonneg hβ.1,abs_of_pos (by norm_num : (0:ℝ)<32)]
    unfold clip
    linarith only [(mul_le_of_le_one_left (abs_nonneg _) hβ.2).trans ha]

/-- The fixed normal branch supplies the same shock term. Two defects
bound the other four heat integrals, work, field and placement together. -/
theorem piston_reconstruction (hβ : β ∈ slab) (h : Piston d β q u)
    (hp : Continuous p) (hs : ∀ t ∈ slab, p t ∈ slab) (w : Block)
    (he : dist w (step β (net_cont (shockInput_cont d) hp) (packet_fits (mix d)) w) ≤ e)
    (hr : ∀ t ∈ slab, |p t - push (remaining d p (safe w)) t| ≤ r) :
    let v := safe w
    let D := (32*r+48*e)/25
    let M := (4*r+56*e)/25
    let B := M+D/6
    let k := relaxation d β q u
    let l := relaxation d β p v
    Near u v M ∧ (∀ t ∈ slab,
      |q t-p t| ≤ D ∧
      |(∫ s in (0:ℝ)..t, 2 * pressureInc d q u s * q s) - kinetic p t| ≤ D ∧
      |remaining d q u t - remaining d p v t| ≤ D+6*M ∧
      |pressureInc d q u t - pressureInc d p v t| ≤ (D+6*M)/16 ∧
      |k t-l t| ≤ 3*B/16 ∧
      ∀ P : Coupled.Vec,
        let U := advanced d u (shift q t) t P
        let V := advanced d v (shift p t) t P
        |U 0 - V 0| ≤ t*D ∧ |U 1 - V 1| ≤ t*M ∧ U 2 = V 2) ∧
    |dragH u 1 - dragH v 1| ≤ 2*B ∧ |fluidH k u 1-fluidH l v 1| ≤ 5*B/2 ∧
    |solidH k u 1-solidH l v 1| ≤ 5*B/4 ∧ |slipH (mix d) u 1-slipH (mix d) v 1| ≤ 2*B := by
  obtain ⟨hd,hm⟩ := cycle_residual (mix_range d) hβ (shockInput_cont d) (packet_fits _)
    h hp hs w he hr
  have hc : ∀ i, Box 0 1 1 (safe w i) := fun i => (safe_cont w i).continuousOn
  have hb (t : ℝ) (ht : t ∈ slab) := bath_error hβ h hs hc (safe_size w) hd hm ht
  have hu := solution_bound (mix_range d) hβ (packet_fits _) h.rays
  have hk (t : ℝ) (_ : t ∈ slab) : |relaxation d β q u t| ≤ 1/16 := by
    have hw := rate_window hβ (net (shockInput d) q) packet u t
    exact abs_le.mpr ⟨by unfold relaxation; linarith only [hw.1],hw.2⟩
  refine ⟨hm,?_,?_⟩
  · intro t ht
    obtain ⟨hw,hT,hp',hk'⟩ := hb t ht
    exact ⟨hd t ht,hw,hT,hp',hk',shifted_error h hp hc hd hm ht⟩
  · refine heat_errors h.rays.solves hc
      (rate_continuous β (net_cont (shockInput_cont d) hp) packet (safe_cont w)).continuousOn
      (mix_range d) hk (fun t ht => (hb t ht).2.2.2) hu (safe_size w) ?_
    intro i t ht x hx
    exact (hm i t ht x hx).trans (le_add_of_nonneg_right
      (div_nonneg ((abs_nonneg _).trans (hd t ht)) (by norm_num)))

end Kasumi.Bath
end
#print axioms Kasumi.Bath.shifted_error
#print axioms Kasumi.Bath.bath_error
#print axioms Kasumi.Bath.piston_reconstruction
