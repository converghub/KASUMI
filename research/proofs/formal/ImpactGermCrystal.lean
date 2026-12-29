import ImpactGermRange
import ImpactGermCurrent

/-! A genuine three-dimensional example. Fix the compression and
requested irreversible power. One smooth law with positive temperature
works for every point, boost and unit material axis. All rank-one tests
here are at the traces. No assertion of stability throughout the strip
between them is made. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Coupled PhaseAffine CrystalStability

def crystalTune (A : Crystal) (d q : ℝ) :=
  tune (thermalEOS A) (1-0) (1-d) (specificEntropy A 0) (specificEntropy A d)
    (q / impedance A d)

structure CrystalTrial (A : Crystal) (ν w : Vec) (v : Caloric) (d q : ℝ) : Prop where
  left : Agrees (thermalEOS A) v (1-0) (specificEntropy A 0)
  right : Agrees (thermalEOS A) v (1-d) (specificEntropy A d)
  elliptic : ∀ δ, δ = 0 ∨ δ = d → EllipticAt A ν v (squeeze ν δ) (specificEntropy A δ)
  currents : readings A ν w d v (specificEntropy A 0) (specificEntropy A d) =
    experiment A ν w d 0
  lax : FirstLax A ν w v d (specificEntropy A 0) (specificEntropy A d) ↔
    A.μ < A.K + A.B * d^2
  fields : ∀ x,
    let l := crystal A ν w 0
    let r := crystal A ν w d
    let D := speed A ν w d
    let a := specificEntropy A 0
    let b := specificEntropy A d
    Equations l x 0 0 ∧ Equations r x 0 0 ∧ conservative l r x ν D ∧
      SolidFront l r x ν D v a b ∧ heating l r x ν D v a b = q ∧
      isentropic l r x ν D v a b = totalHeat A d - q ∧
      Law l r x ν D (totalHeat A d - q) q 0 0 0

variable (A : Crystal) {ν : Vec} {d q : ℝ} {v : Caloric}

theorem crystal_tuned (hd : 0 < d) (hu : d < 1) (hq : 0 < q) :
    Tuned (thermalEOS A) (crystalTune A d q) (1-0) (1-d) (specificEntropy A 0)
      (specificEntropy A d) (q / impedance A d) := by
  apply tune_spec (sub_pos.mpr hu) (by linarith only [hd]) (crystal_entropy A hd) _
    (div_pos hq (impedance_pos A d))
  exact (Real.continuous_exp.continuousAt.add continuousAt_const)

theorem crystal_trial (hd : 0 < d) (hu : d < 1) (hn : dot ν ν = 1) (w : Vec)
    (ht : Tuned (thermalEOS A) v (1-0) (1-d) (specificEntropy A 0)
      (specificEntropy A d) (q / impedance A d)) : CrystalTrial A ν w v d q := by
  have hl := ht.upstream (specificEntropy A 0)
  have hr := ht.downstream
  refine ⟨hl,hr,fun δ hδ => ?_,?_,?_,fun x => ?_⟩
  · apply crystal_elliptic A hn hd hu hδ
    rcases hδ with rfl|rfl
    · exact hl
    exact hr
  · rw [experiment,unshifted,sub_zero]
    exact Prod.ext (response_eq A hn hl w) (response_eq A hn hr w)
  · rw [lax_transfer A hn hl hr]
    simpa only [unshifted,sub_zero] using first_lax_iff A w hn hd hu 0
  have h := crystal_front A w hn hd hu x
  have hm : 0 < rate (crystal A ν w 0) x ν (speed A ν w d) :=
    by rw [upstream_rate]; exact impedance_pos A d
  obtain ⟨ha,he⟩ := forward h hm (g := q / impedance A d) (v := v)
    (by rw [volume_crystal,volume_crystal]; exact ht)
  rw [upstream_rate,mul_div_cancel₀ q (impedance_pos A d).ne'] at he
  obtain ⟨h₁,h₂,_,_,_,_,h₃⟩ := (shock_family A w hn hd hu).2.2 x
  have hc := split ha
  rw [h₃,he] at hc
  have hπ := ((solid_characterization hn h.left h.right h.potential h.commonW h.commonP
    h.crossing).mp h).1
  refine ⟨h₁,h₂,hπ,ha.front,he,hc,?_⟩
  have hw := Law.solid ha.front
  rw [hc,he] at hw
  exact hw

theorem crystal_uniform (hd : 0 < d) (hu : d < 1) (hq : 0 < q) :
    ∃ v, Smooth v ∧ Warm v ∧ ∀ ν, dot ν ν = 1 → ∀ w, CrystalTrial A ν w v d q := by
  have ht := crystal_tuned A hd hu hq
  exact ⟨_,ht.smooth (smooth_thermalEOS A),keeps_warm ht.toPreserves (warm_thermalEOS A),
    fun _ hn w => crystal_trial A hd hu hn w ht⟩

theorem crystal_range (hd : 0 < d) (hu : d < 1) (hn : dot ν ν = 1) (w : Vec) (q : ℝ) :
    (∃ v, Smooth v ∧ Warm v ∧ CrystalTrial A ν w v d q) ↔ 0 < q := by
  constructor
  · rintro ⟨v,_,_,h⟩
    obtain ⟨_,_,_,hf,he,_⟩ := h.fields 0
    exact ((heating_sign hf).2.mpr (crystal_entropy A hd).ne).trans_eq he
  intro hq
  obtain ⟨v,hs,hw,h⟩ := crystal_uniform A hd hu hq
  exact ⟨v,hs,hw,h ν hn w⟩

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.crystal_tuned
#print axioms Kasumi.Impact.Interface.Germ.crystal_trial
#print axioms Kasumi.Impact.Interface.Germ.crystal_uniform
#print axioms Kasumi.Impact.Interface.Germ.crystal_range
