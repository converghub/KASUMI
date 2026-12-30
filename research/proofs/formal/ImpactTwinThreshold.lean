import ImpactTwinMinimax

/-! Exact tolerance for recovering the five tested heating channels
from arrival and a noisy quadratic density integral. The four common
channels are always exact. The shock channel has a sharp threshold. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Film

def quadraticGauge (d : Setup) (j i : Bool) (t y z α β γ : ℝ) : Statistic :=
  fun S u => gauge S.liquid S.depth u.left j i t y z (fun x => α+β*x+γ*x^2) (record d u)

def heatOutput (d : Setup) (φ : Bool → Scalar) (k : Fin 5) : Statistic :=
  fun _ u => Solution.heating d u φ k

def fiveGuarantee (d : Setup) (o : Shot) (a : Fluid) {S : Stack} (u : Window S)
    (X : Statistic) (φ : Bool → Scalar) (ε E : ℝ) (Q : ℝ → Fin 5 → ℝ) :=
  ∀ k, guaranteed d o a u X (heatOutput d φ k) ε (if k = 0 then E else 0) (fun r => Q r k)

variable {d : Setup} {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}
  {t ε E : ℝ}

namespace PairedFilm

variable (q : PairedFilm d o a b u v)
include q

theorem gauge_separation (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z α β γ : ℝ) :
    let X := quadraticGauge d j i t y z α β γ
    |X S u - X T v| = |γ| * t^3 * inertiaGap S T := by
  dsimp only [quadraticGauge]
  rw [←q.twin.common.liquid,←q.twin.common.depth,←q.shared.left]
  have hx := q.gauge_quadratic j i ht he y z α β γ
  dsimp only at hx
  rw [hx,abs_mul,abs_mul,abs_of_pos (pow_pos ht 3),abs_of_pos q.twin.inertia_positive]

theorem shock_separation (φ : Bool → Scalar) :
    |heatOutput d φ 0 S u - heatOutput d φ 0 T v| =
      |incidentWeight o u.start φ| * (b.heat o.d - a.heat o.d) := by
  have h := sub_pos.mpr (q.twin.first.heat_strict q.twin.second q.twin.order)
  rw [abs_sub_comm]
  dsimp only [heatOutput]
  rw [q.measured.shock,abs_mul,abs_of_pos h]

theorem five_radius (X : Statistic) (φ : Bool → Scalar) (hε : 0 ≤ ε) :
    (∃ Q, fiveGuarantee d o a u X φ ε E Q) ↔
      (if 2*ε < |X S u - X T v| then 0
       else |incidentWeight o u.start φ| * (b.heat o.d - a.heat o.d)/2) ≤ E := by
  have h := q.exact_radius (E := E) X (heatOutput d φ 0) hε
  rw [sharpRadius,q.shock_separation] at h
  constructor
  · rintro ⟨Q,hQ⟩
    exact h.mp ⟨fun z => Q z 0,hQ 0⟩
  intro hE
  have hr (k : Fin 5) : sharpRadius (X S u) (X T v) (heatOutput d φ k S u)
      (heatOutput d φ k T v) ε ≤ (if k = 0 then E else 0) := by
    by_cases hk : k = 0
    · subst k
      rw [if_pos rfl,sharpRadius,q.shock_separation]
      exact hE
    simp only [sharpRadius,heatOutput,if_neg hk,q.measured.heat φ k hk,
      sub_self,abs_zero,zero_div,ite_self,le_refl]
  refine ⟨fun z k => nearestOrMid (X S u) (X T v) (heatOutput d φ k S u)
    (heatOutput d φ k T v) ε z,fun k => ?_⟩
  exact (q.two_checks _ _ _).mpr (sufficient_radius (hr k))

theorem quadratic_radius (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish)
    (y z α β γ : ℝ) (φ : Bool → Scalar) (hε : 0 ≤ ε) :
    (∃ Q, fiveGuarantee d o a u (quadraticGauge d j i t y z α β γ) φ ε E Q) ↔
      (if 2*ε < |γ| * t^3 * inertiaGap S T then 0
       else |incidentWeight o u.start φ| * (b.heat o.d - a.heat o.d)/2) ≤ E := by
  have h := q.gauge_separation j i ht he y z α β γ
  dsimp only at h
  rw [q.five_radius _ _ hε,h]

theorem exact_threshold (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish)
    (y z α β γ : ℝ) (hε : 0 ≤ ε) :
    (∃ Q, fiveGuarantee d o a u (quadraticGauge d j i t y z α β γ) ones ε 0 Q) ↔
      2*ε < |γ| * t^3 * inertiaGap S T := by
  have hp : 0 < |incidentWeight o u.start ones| := by
    rw [weight_one o u.early]
    exact abs_pos.mpr (mul_pos (by norm_num) (neg_pos.mpr u.early)).ne'
  have hq := half_pos (mul_pos hp (sub_pos.mpr
    (q.twin.first.heat_strict q.twin.second q.twin.order)))
  rw [q.quadratic_radius j i ht he y z α β γ ones hε]
  split
  · rename_i h
    exact iff_of_true le_rfl h
  rename_i h
  exact iff_of_false (not_le.mpr hq) h

end PairedFilm

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.PairedFilm.gauge_separation
#print axioms Kasumi.Impact.Echo.PairedFilm.shock_separation
#print axioms Kasumi.Impact.Echo.PairedFilm.five_radius
#print axioms Kasumi.Impact.Echo.PairedFilm.quadratic_radius
#print axioms Kasumi.Impact.Echo.PairedFilm.exact_threshold
