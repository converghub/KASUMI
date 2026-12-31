import quad_packet

/-! WP 54. Computed integrals, a rounded inverse and simultaneous field guarantees. -/
noncomputable section

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

namespace Scene

variable (f : Scene)

def reversible (U : ℚ) (j : ℕ) :=
  let E := expCap f.A j
  let w := U*(U^2-1)/(U^2+2)
  (19/16*E + w*(E*f.A))*(2*f.R)^3 + w*E*f.D*(f.R*(2*f.R)^3)

def outgoing (U : ℚ) (j : ℕ) :=
  (∑ i, rationalGain 1 f.D f.R f.A U j i) + f.reversible U j

namespace Physical
variable {f : Scene} (h : Physical f) {U c r : ℚ} {x δ : ℝ} {p : Active.Mixed}
include h

theorem net_bound (hx : 1 < x) (hc : 1 < c) (hxU : x ≤ U) (hcU : c ≤ U)
    (he : |x-c| ≤ (r:ℝ)) (hp : Onset.Closed (wave x) f.M f.Y f.Z f.b f.a δ p)
    (j : ℕ) (u : Fin 3 → ℕ) (e : Read) :
    let q := f.place c
    |(∑ i, p.eight (Window.test f.R) (observed e) i) - (q.net e u:ℝ)| ≤
      (((∑ i, rationalGain 1 f.D f.R f.A U j i)*r + q.error 1 0 u:ℚ):ℝ) := by
  intro q
  have g := h.domain
  have hv : (1:ℝ) < c := by exact_mod_cast hc
  have hl := lt_min hx hv
  have hu := hc.trans_le hcU
  have hq := (Drive.canonical f.M f.Y f.Z g.left g.right hv).2
  have B := support_box f.Y f.Z (Rat.cast_nonneg.mpr g.size) g.support g.phase
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_sum]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ ((h.regular hc).total hq e u))
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have a := ledger_change f.M f.Y f.Z g.left g.right hl g.test B
    ⟨min_le_left _ _,hxU⟩ ⟨min_le_right _ _,Rat.cast_le.mpr hcU⟩ hp hq (observed e) (observed e) i
  rw [sub_self,abs_zero,add_zero] at a
  exact a.trans (mul_le_mul (rational_bound g.size hu.le g.test g.support g.phase j i)
    he (abs_nonneg _) (Rat.cast_nonneg.mpr (h.nonnegative hu j i)))

theorem packet_signs (hc : 1 < c) (U r t : ℚ) (j : ℕ) (e : Read) :
    let q := f.place c
    Gram.signs (q.packet U r t j e).values.get ∧
    Gram.signs (Window.ledger q.R q.M q.Y q.Z q.b q.a q.x (observed e)) := by
  intro q
  rw [q.packet_values]
  exact ⟨q.center_positive h.2.2.2 hc _ _, q.exact_positive h.2.2.2 hc _⟩

theorem reversible_bound (hu : 1 ≤ U) (j : ℕ) :
    workRate (tsupport (Window.test f.R)) 1 f.D U f.A ≤ (f.reversible U j:ℝ) := by
  let W := tsupport (Window.test f.R)
  have hR : (0:ℝ) ≤ f.R := Rat.cast_nonneg.mpr h.domain.size
  have hA := (support_box f.Y f.Z hR h.domain.support h.domain.phase).phase_nonneg
  have hw := work_nonneg (x:=(U:ℝ)) (by exact_mod_cast hu)
  have hD : (0:ℝ) ≤ f.D := derivative_nonneg h.domain.test
  have hf : volume.real (footprint W) ≤ (2*(f.R:ℝ))^3 := by
    simpa only [Axis,Fintype.card_fin] using cube_volume hR (footprint_box hR h.domain.support)
  have hs := area_box h.domain.test.test.compact hR h.domain.support
  have hs' := area_nonneg W
  have hp := measureReal_nonneg (μ := volume) (s := footprint W)
  have hE := exp_cap f.A j
  have he := (Real.exp_pos _).le.trans hE
  have hw' : 0 ≤ (U:ℝ)*((U:ℝ)^2-1)/(U^2+2) := hw
  unfold workRate sheetRate workSlope Heating.work reversible
  dsimp
  push_cast
  rw [mul_one]
  gcongr

theorem outgoing_bound (hu : 1 ≤ U) (j : ℕ) :
    totalRate (tsupport (Window.test f.R)) 1 f.D U f.A f.R +
      workRate (tsupport (Window.test f.R)) 1 f.D U f.A ≤ (f.outgoing U j:ℝ) := by
  have a := h.domain
  rw [outgoing,Rat.cast_add,Rat.cast_sum]
  apply add_le_add _ (h.reversible_bound hu j)
  refine Finset.sum_le_sum fun i _ => ?_
  simpa using rational_bound a.size hu a.test a.support a.phase j i

end Physical
end Scene

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

namespace Scene.Physical

variable {f : Scene} (h : Physical f) {U c r : ℚ} {x δ : ℝ} {p : Active.Mixed}

include h
theorem transit (hx : 1 < x) (hc : 1 < c) (hxU : x ≤ U) (hcU : c ≤ U)
    (he : |x-c| ≤ (r:ℝ)) (hp : Onset.Closed (wave x) f.M f.Y f.Z f.b f.a δ p)
    (j : ℕ) (u : Fin 3 → ℕ) (e : Read) :
    let q := f.place c
    |p.reversible (Window.test f.R) - (q.workQ e u:ℝ)| ≤
      ((f.reversible U j*r+q.error 0 q.beta u:ℚ):ℝ) ∧
    |p.outflow (Window.test f.R) - (q.outward e u:ℝ)| ≤
      ((f.outgoing U j*r+q.error 1 q.beta u:ℚ):ℝ) := by
  intro q
  have g := h.domain
  have hv := (Rat.cast_lt (K:=ℝ)).mpr hc
  rw [Rat.cast_one] at hv
  have hl := lt_min hx hv
  have hu : 1 ≤ U := hc.le.trans hcU
  have hq := (Drive.canonical f.M f.Y f.Z g.left g.right hv).2
  have B := support_box f.Y f.Z (Rat.cast_nonneg.mpr g.size) g.support g.phase
  have a := outflow_change f.M f.Y f.Z g.left g.right hl g.test B
    ⟨min_le_left _ _,hxU⟩ ⟨min_le_right _ _,Rat.cast_le.mpr hcU⟩ hp hq
  have w := work_rate f.M f.Y f.Z g.left g.right hl (hx.le.trans hxU) g.test B
  have s := w.2 x ⟨min_le_left _ _,hxU⟩ c ⟨min_le_right _ _,Rat.cast_le.mpr hcU⟩
  dsimp only at s
  rw [← same_reversible f.M f.Y f.Z hp] at s
  rw [Rat.cast_one] at w a s
  have rwk := h.reversible_bound hu j
  have rout := h.outgoing_bound hu j
  have h₁ : (0:ℝ) ≤ f.reversible U j := w.1.trans rwk
  have h₂ : (0:ℝ) ≤ f.outgoing U j := by
    rw [outgoing,Rat.cast_add]
    exact add_nonneg (Rat.cast_nonneg.mpr (Finset.sum_nonneg
      (fun i _ => h.nonnegative (hc.trans_le hcU) j i))) h₁
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_add,Rat.cast_mul]
  refine ⟨(abs_sub_le _ _ _).trans (add_le_add ?_ ((h.regular hc).work hq e u)),
    (abs_sub_le _ _ _).trans (add_le_add ?_ ((h.regular hc).outward hq e u))⟩
  · exact s.trans (mul_le_mul rwk he (abs_nonneg _) h₁)
  exact a.trans (mul_le_mul rout he (abs_nonneg _) h₂)

end Scene.Physical

end Kasumi.Drive.Measurement

namespace Kasumi.Drive.Measurement
open General Coupled Set Metric MeasureTheory Validation.Moving
open Heating Quadrature
open scoped ENNReal

namespace Scene

/-- Sum of the componentwise intervals. A separate linear query can
remove the time moment before taking absolute values. -/
theorem sum_recovery {R : ℚ} {x : ℝ} {p : Active.Mixed} {v : Packet} {e : Read}
    (h : v.Covers R x p e) :
    |(∑ i, p.eight (Window.test R) (observed e) i) - ((∑ i, v.values.get i:ℚ):ℝ)| ≤
      ((v.budget-v.radius:ℚ):ℝ) := by
  rw [Rat.cast_sum,← Finset.sum_sub_distrib,Packet.budget,add_sub_cancel_left,Rat.cast_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ => by simpa using h.2 (observed e) i))

namespace Physical
variable {f : Scene} (h : Physical f) {k d τ : ℚ} {n : ℕ}
include h

/-- The predicted field and the eight rational estimates refer to a common
strength and a common realization. The thermal statements apply also to
other feedback parameters whenever the stated closed solution exists. -/
theorem end_to_end (hk : 0 ≤ k) (hd : 1/2 < d) (ht : 0 < τ) (hn : 0 < n)
    (j : ℕ) (trials : List ℚ) (e : Read) :
    let v := f.adaptive k d τ n j trials e
    let q := (f.place v.center).trialField
    let φ := Window.test f.R
    f.admitted k d (recover k d) (f.exact (recover k d)) ∧
    Family f.M f.Y f.Z f.b f.a v.center q ∧
    v.budget < τ ∧
    ∀ x δ p, f.compatible k d 0 x δ p →
      x = recover k d ∧
      (∀ ψ, Test univ ψ → WeakSystem p ψ) ∧
      (∑ i, p.eight φ (observed e) i) = (e 2:ℝ) + p.outflow φ - p.reversible φ ∧
      v.Covers f.R x p e ∧
      |x-v.center| + ∑ i, |p.eight φ (observed e) i - (v.values.get i:ℝ)| ≤ (v.budget:ℝ) ∧
      (δ = 1/8 → Onset.SameFuture (f.exact (recover k d)) p ∧
        Wave.AccuracyGoal f.region n f.M v.center v.radius τ p q) := by
  intro v q φ
  have g := h.domain
  have a := h.adaptive_valid hk hd ht hn j trials e
  have b := h.realization hk hd
  have hc : (1:ℝ) < v.center := by exact_mod_cast a.1
  refine ⟨b,Drive.canonical _ _ _ g.left g.right hc,a.2.1,?_⟩
  intro x δ p hp
  obtain ⟨u,w⟩ := a.2.2 x δ p hp
  have hx := h.unique_strength hk hd hp
  refine ⟨hx,fun ψ t => (hp.2.1.tests ψ t).2,
    balanced _ _ _ hp.2.1 g.test.test (observed e),u,v.norm u,?_⟩
  intro hδ
  refine ⟨?_,w hδ⟩
  subst δ
  subst x
  exact complete_family _ _ _ g.left g.right b.1 ⟨hp.1,hp.2.1⟩

end Physical
end Scene

end Kasumi.Drive.Measurement

end

#print axioms Kasumi.Drive.Measurement.Scene.Physical.net_bound
#print axioms Kasumi.Drive.Measurement.Scene.Physical.packet_signs
#print axioms Kasumi.Drive.Measurement.Scene.Physical.reversible_bound
#print axioms Kasumi.Drive.Measurement.Scene.Physical.outgoing_bound
#print axioms Kasumi.Drive.Measurement.Scene.Physical.transit
#print axioms Kasumi.Drive.Measurement.Scene.sum_recovery
#print axioms Kasumi.Drive.Measurement.Scene.Physical.end_to_end
