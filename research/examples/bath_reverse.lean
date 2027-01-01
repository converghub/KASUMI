import bath_opening
import bath_emission
import bath_storage
import bath_scatter
import bath_independent
import release_decision

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Kasumi.Release
variable {d e : Branch} {p q : ℝ → ℝ} {u v : Flow} {β γ t y : ℝ}

theorem branch_rays (hβ : β ∈ slab) (hγ : γ ∈ slab) (h : Piston d β q u) (k : Piston e γ p v)
    (ht : t ∈ slab) (i : Idx) (x : ℝ) (hx : x ∈ slab) :
    |u i t x - v i t x| ≤ 0.00006+t*0.00281 := by
  let m := dist (readOn u h.rays.solves.cont) (readOn v k.rays.solves.cont)
  have hm : 0 ≤ m := dist_nonneg
  have he := (metric_estimate h.rays.solves.cont k.rays.solves.cont hm).mp le_rfl
  have hv := solution_bound (mix_range e) hγ (packet_fits _) k.rays
  have hF := independent_drives hβ hγ h k he
  have hh (j : Idx) {s z : ℝ} (hs : s ∈ slab) (hz : z ∈ slab) :=
    scatter_stability (mix_range d) (run_system h.rays) (run_system k.rays)
      (fun j z hz => by rw [h.rays.initial j z hz,k.rays.initial j z hz]) hv hF j hs hz
  have hmix : 2*|mix d - mix e| ≤ 0.00006 := by linarith only [mixing_close d e]
  have hmax : m ≤ 0.00006+(0.072*m + 0.0026) := by
    apply (metric_estimate h.rays.solves.cont k.rays.solves.cont (by positivity)).mpr
    intro j s hs z hz
    exact (hh j hs hz).trans (add_le_add hmix (mul_le_of_le_one_left (by positivity) hs.2))
  exact (hh i ht hx).trans (add_le_add hmix
    (mul_le_mul_of_nonneg_left (by linarith only [hmax]) ht.1))

theorem heat_advantage (hy : y ∈ Icc 0.6 0.601) (hβ : β ∈ slab) (hγ : γ ∈ slab)
    (h : Piston Release.direct β q u) (k : Piston (split y hy) γ p v) (ht : t ∈ slab) :
    0.0026*t-0.00012 ≤ remaining Release.direct q u t - remaining (split y hy) p v t := by
  have he := (abs_le.mp (slice_energy h.rays.solves.cont k.rays.solves.cont ht
    (energy_packet hβ h ht) (energy_packet hγ k ht) (branch_rays hβ hγ h k ht))).2
  have hk : 0 ≤ kinetic p t := by unfold kinetic; positivity
  rw [heat_split,heat_split]
  unfold temp heatIn
  linarith only [he,input_advantage hy ht,kinetic_ceiling hβ h ht (input_ceiling _ ht),hk,ht.1]

/-- Changing how heat does normal work reverses the surface ordering,
uniformly in both independent gains and intermediate volume. -/
theorem surface_reversal (hy : y ∈ Icc 0.6 0.601) (hβ : β ∈ slab) (hγ : γ ∈ slab)
    (h : Piston Release.direct β q u) (k : Piston (split y hy) γ p v) :
    0.000014 < surfaceAt Release.direct 1 - surfaceAt (split y hy) 1 ∧
    0.000028 < axis (split y hy) (shift p 1) 1 edge - axis Release.direct (shift q 1) 1 edge := by
  refine ⟨surface_gap hy,?_⟩
  have h₁ : (1:ℝ) ∈ slab := ⟨zero_le_one,le_rfl⟩
  have hs := surface_split hy
  rw [observe,material_surface _ h₁] at hs
  rw [(advanced_motion _ v (shift_size hγ k h₁).1 h₁).2.1,
    (advanced_motion _ u (shift_size hβ h h₁).1 h₁).2.1]
  linarith only [opening_gap hβ hγ h k (fun _ ht => heat_advantage hy hβ hγ h k ht),hs.1,surface_box.1.2]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.branch_rays
#print axioms Kasumi.Bath.heat_advantage
#print axioms Kasumi.Bath.surface_reversal
