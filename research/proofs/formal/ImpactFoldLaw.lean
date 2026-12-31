import ImpactCriticalPressure

/-! Test which side of the minimum is being measured using an explicit
slope. A vanishing slope inside a release gives a unique noiseless gas
law and a quadratic lower bound against every other compatible one. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Set

variable {o : Shot} {a b : Fluid} {L : Load} {x : ℝ}

theorem tangent_support (ha : Fits o a) (hb : Fits o b)
    (hx : 0 ≤ x) (hd : x ≤ o.d) :
    traceSlope o x a.g.γ * (b.g.γ-a.g.γ) +
      softFactor o * (o.d-x) * (b.g.γ-a.g.γ)^2 ≤ response o b x - response o a x := by
  have pc : scale o * convexRemainder (halfWidth o) (coord o x) =
      softFactor o * (o.d-x) := by
    rw [convexRemainder,coord_sum,softFactor]
    ring
  rw [←pc,rarefaction ha hx hd,rarefaction hb hx hd,traceSlope]
  rcases lt_trichotomy a.g.γ b.g.γ with h|h|h
  · have k := mul_le_mul_of_nonneg_left (tangents (shapes hb h) (in_domain o hx hd)).1
      (scale_pos o).le
    unfold gap at k
    linarith only [k]
  · rw [h]; simp
  have k := mul_le_mul_of_nonneg_left (tangents (shapes ha h) (in_domain o hx hd)).2
    (scale_pos o).le
  unfold gap at k
  linarith only [k]

theorem preimage (o : Shot) (a b : Fluid) (L : Load) :
    (signal o L a ≤ signal o L b ↔
      response o a (signal o L a) ≤ response o b (signal o L a)) ∧
    (signal o L a < signal o L b ↔
      response o a (signal o L a) < response o b (signal o L a)) := by
  have hx := ((incident o a).star_pos L).le
  have hv := ((transmitted L hx).mp rfl).symm
  unfold signal
  rw [hv,←not_le (b := (incident o a).star L) (a := (incident o b).star L),
    ←not_le (b := L.v _) (a := response o b _),
    Incident.compare_low _ _ hx,Incident.compare_high _ _ hx]
  simp only [Incident.residual,show (incident o b).d = o.d from rfl,response]
  constructor <;> constructor <;> intro h <;> linarith only [h]

theorem choose_side (ha : Fits o a) (hs : L.Z o.d < o.Z) :
    (traceSlope o (signal o L a) a.g.γ ≤ 0 → down o (signal o L) a) ∧
    (0 ≤ traceSlope o (signal o L a) a.g.γ → up o (signal o L) a) := by
  have hd := soft_rise ha hs
  have k (b : Fluid) (hb : Fits o b) : 0 ≤ traceSlope o (signal o L a) a.g.γ *
      (b.g.γ-a.g.γ) → signal o L a ≤ signal o L b := by
    intro he
    apply (preimage o a b L).1.mpr
    exact sub_nonneg.mp ((add_nonneg he (mul_nonneg (mul_nonneg (factor_positive o).le
      (sub_nonneg.mpr hd.le)) (sq_nonneg _))).trans
      (tangent_support ha hb ((incident o a).star_pos L).le hd.le))
  exact ⟨fun he b hb hg => k b hb (mul_nonneg_of_nonpos_of_nonpos he (sub_nonpos.mpr hg)),
    fun he b hb hg => k b hb (mul_nonneg he (sub_nonneg.mpr hg))⟩

theorem at_fold (ha : Fits o a) (hs : signal o L a = critical ha) :
    L.Z o.d < o.Z ∧
    traceSlope o (signal o L a) a.g.γ = 0 ∧
    (∀ b, Fits o b → softGain o L * (b.g.γ-a.g.γ)^2 ≤ signal o L b - signal o L a) ∧
    (∀ b, Fits o b → (signal o L b = signal o L a ↔ b = a)) := by
  have hx := ((incident o a).star_pos L).le
  have hd : signal o L a < o.d := hs.trans_lt ((critical_location ha).2.trans
    (by linarith [o.rise]))
  have m : L.Z o.d < o.Z := by
    apply lt_of_not_ge
    intro h
    apply not_le.mpr hd
    apply ((incident o a).reflect L).mpr
    exact ha.Z.le.trans h
  have e := (trace_sign ha hx hd).2.1.mpr hs.symm
  have k := choose_side ha m
  have hg (b : Fluid) (hb : Fits o b) :
      softGain o L * (b.g.γ-a.g.γ)^2 ≤ signal o L b - signal o L a := by
    apply side_gain ha hb m
    intro c hc _
    rcases le_total c.g.γ a.g.γ with he|he
    · exact k.1 e.le c hc he
    exact k.2 e.ge c hc he
  refine ⟨m,e,hg,fun b hb => ⟨fun h => hb.unique ha ?_,fun h => h ▸ rfl⟩⟩
  apply Classical.byContradiction
  intro h'
  exact (sub_pos.mp ((mul_pos (gain_pos m) (sq_pos_of_ne_zero
    (sub_ne_zero.mpr h'))).trans_le (hg b hb))).ne' h

theorem inverse_at_fold (ha : Fits o a) (hb : Fits o b) (hs : signal o L a = critical ha)
    {e : ℝ} (he : signal o L b ≤ signal o L a + e) :
    |b.g.γ-a.g.γ| ≤ Real.sqrt (e / softGain o L) ∧
    |b.heat o.d-a.heat o.d| ≤ o.breadth (Real.sqrt (e / softGain o L)) := by
  have k := at_fold ha hs
  have h : |b.g.γ-a.g.γ| ≤ Real.sqrt (e / softGain o L) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs,le_div_iff₀ (gain_pos k.1),mul_comm]
    exact (k.2.2.1 b hb).trans (by linarith only [he])
  exact ⟨h,by rw [ha.heat,hb.heat]; exact o.diameter ha.allowed hb.allowed h⟩

theorem critical_density (ha : Fits o a) (R : Fluid) :
    ∃! ρ : ℝ, ∃ hr : 0 < ρ, signal o (receiver R ρ hr).load a = critical ha := by
  have hx := (critical_location ha).1
  have hd : critical ha ≤ o.d := (critical_location ha).2.le.trans (by linarith [o.rise])
  have hv := (piston_pos o).trans_le (reduces ha hx.le hd)
  refine ⟨required R (critical ha) (response o a (critical ha)),
    ⟨required_pos R hx hv,?_⟩,?_⟩
  · exact (transmitted _ hx.le).mpr ((loading R hx hv _).mpr rfl)
  rintro r ⟨hr,he⟩
  exact (loading R hx hv hr).mp ((transmitted _ hx.le).mp he)

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.tangent_support
#print axioms Kasumi.Impact.Echo.preimage
#print axioms Kasumi.Impact.Echo.choose_side
#print axioms Kasumi.Impact.Echo.at_fold
#print axioms Kasumi.Impact.Echo.inverse_at_fold
#print axioms Kasumi.Impact.Echo.critical_density
