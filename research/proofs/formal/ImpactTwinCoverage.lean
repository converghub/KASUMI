import ImpactTwinRange
import ImpactTwinVolume

/-! Exact sensor coverage during any subinterval of the recorded
post-impact time, for any member of the paired-film family. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Film MeasureTheory

variable {d : Setup} {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}
  {t e l r x y : ℝ}

theorem positive_span (ht : 0 ≤ t) (he : t < e) (hw : l < r) : 0 < spanVolume t e l r :=
  div_pos (mul_pos (sub_pos.mpr hw) (sub_pos.mpr (pow_lt_pow_left₀ he ht (by decide))))
    zero_lt_two

namespace PairedFilm

variable (q : PairedFilm d o a b u v)
include q

theorem measure_signal (ht : 0 ≤ t) (he : t ≤ e) (hf : e ≤ u.finish)
    (hl : firstRay T ≤ l) (hw : l ≤ r) (hr : r ≤ S.water.v) (P : X → Prop)
    (hp : ∀ᵐ z ∂volume, z ∈ u.box → (P z ↔ 0 < z 0 ∧ l * z 0 < z 1 ∧ z 1 ≤ r * z 0)) :
    volume.real (seen u t e P) = spanVolume t e l r := by
  have h : r ≤ T.water.v := by rw [←q.twin.common.water]; exact hr
  have hs : seen u t e P = seen v t e P := by rw [seen,seen,q.shared.box]
  rw [hs]
  apply measured_region v q.second.oriented q.twin.released.2 ht he (hf.trans_eq q.shared.finish)
    hl hw h P
  rwa [←q.shared.box]

theorem mass_almost (j i : Bool) :
    ∀ᵐ z ∂volume, z ∈ u.box →
      ((sample (record d u) j i z).ρ z ≠ (sample (record d v) j i z).ρ z ↔ changed S T z) := by
  obtain ⟨x,y,h⟩ := q.twin.density_rays
  filter_upwards [omit_ray u x,omit_ray u y] with z hx hy hz
  rw [q.twin.density_test q.shared d j i hz.1.2 h,and_iff_left ⟨hx hz,hy hz⟩]

theorem mass_measure (j i : Bool) (ht : 0 ≤ t) (he : t ≤ e) (hf : e ≤ u.finish) :
    volume.real (seen u t e (fun z =>
      (sample (record d u) j i z).ρ z ≠ (sample (record d v) j i z).ρ z)) =
      spanVolume t e (firstRay T) S.water.v :=
  q.measure_signal ht he hf le_rfl ((ray_order T).trans q.twin.nested.2.2.2.le)
    le_rfl _ (q.mass_almost j i)

theorem record_measure (j i : Bool) (ht : 0 ≤ t) (he : t ≤ e) (hf : e ≤ u.finish) :
    volume.real (seen u t e (fun z => sample (record d u) j i z ≠ sample (record d v) j i z)) =
      spanVolume t e (firstRay T) S.water.v :=
  q.measure_signal ht he hf le_rfl ((ray_order T).trans q.twin.nested.2.2.2.le)
    le_rfl _ (Filter.Eventually.of_forall (q.observed.support j i))

theorem velocity_measure (j i : Bool) (ht : 0 ≤ t) (he : t ≤ e) (hf : e ≤ u.finish) :
    volume.real (seen u t e (fun z =>
      (sample (record d u) j i z).v z 0 ≠ (sample (record d v) j i z).v z 0)) =
      spanVolume t e (firstRay T) (lastRay T) := by
  apply q.measure_signal ht he hf le_rfl (ray_order T) q.twin.nested.2.2.2.le
  filter_upwards [omit_ray u (lastRay T),omit_ray u (velocityRay S T)] with z hx hy hz
  rw [q.twin.velocity_test q.shared d j i hz.1.2,and_iff_left (hy hz),velocityZone,
    lt_iff_le_and_ne (a := z 1),and_iff_left (hx hz)]

theorem reversal_measure (j i : Bool) (ht : 0 ≤ t) (he : t ≤ e) (hf : e ≤ u.finish)
    (hr : DensityRays S T x y) :
    volume.real (seen u t e (fun z =>
      (sample (record d u) j i z).ρ z < (sample (record d v) j i z).ρ z)) =
      spanVolume t e x y := by
  have p := q.twin
  have hl : firstRay T < x := p.heads.trans hr.left.1
  have hu : y < S.water.v := hr.right.2.trans p.nested.2.2.2
  apply q.measure_signal ht he hf hl.le (hr.left.2.trans hr.right.1).le hu.le
  filter_upwards [omit_ray u y] with z hy hz
  by_cases h : changed S T z
  · obtain ⟨h₁,_,_,_,hm,hn⟩ := p.read_rays q.shared d j i hz.1.2 h
    rw [hm,hn,(hr.signs _ h₁).1,lt_div_iff₀ h.1,div_lt_iff₀ h.1,and_iff_right h.1,
      lt_iff_le_and_ne (a := z 1),and_iff_left (hy hz)]
  rw [p.outside q.shared d j i hz.1.2 h]
  refine iff_of_false (lt_irrefl _) ?_
  rintro ⟨h₁,h₂,h₃⟩
  exact h ⟨h₁,(mul_lt_mul_of_pos_right hl h₁).trans h₂,
    h₃.trans (mul_le_mul_of_nonneg_right hu.le h₁.le)⟩

theorem advantage (j i : Bool) (ht : 0 ≤ t) (he : t < e) (hf : e ≤ u.finish) :
    let m := volume.real (seen u t e (fun z =>
      (sample (record d u) j i z).ρ z ≠ (sample (record d v) j i z).ρ z))
    let n := volume.real (seen u t e (fun z =>
      (sample (record d u) j i z).v z 0 ≠ (sample (record d v) j i z).v z 0))
    0 < n ∧ n < m ∧ m - n = spanVolume t e (lastRay T) S.water.v := by
  dsimp only
  rw [q.mass_measure j i ht he.le hf,q.velocity_measure j i ht he.le hf]
  have h : spanVolume t e (firstRay T) S.water.v - spanVolume t e (firstRay T) (lastRay T) =
      spanVolume t e (lastRay T) S.water.v := by unfold spanVolume; ring
  refine ⟨positive_span ht he (fan_wide _ _ q.twin.released.2),?_,h⟩
  rw [←sub_pos,h]
  exact positive_span ht he q.twin.nested.2.2.2

end PairedFilm

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.positive_span
#print axioms Kasumi.Impact.Echo.PairedFilm.measure_signal
#print axioms Kasumi.Impact.Echo.PairedFilm.mass_almost
#print axioms Kasumi.Impact.Echo.PairedFilm.mass_measure
#print axioms Kasumi.Impact.Echo.PairedFilm.record_measure
#print axioms Kasumi.Impact.Echo.PairedFilm.velocity_measure
#print axioms Kasumi.Impact.Echo.PairedFilm.reversal_measure
#print axioms Kasumi.Impact.Echo.PairedFilm.advantage
