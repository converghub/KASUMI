import ImpactTwinDynamics
import ImpactConstituent

/-! Linear thermal observations on a matched experiment. The probes
include the whole control volume and smooth joined local tests. The
mechanical currents are available even for tests that are not measured. -/
noncomputable section
namespace Kasumi.Impact.Inference
open Coupled Film Echo MeasureTheory
open scoped Classical

variable {o : Shot} {B : Bench o} {a b : Fluid}
    (d : Setup) (E : Study B) (ha : Fits o a) (hb : Fits o b)

structure Meter (E : Study B) where
  test : Bool → Scalar
  allowed : test = ones ∨ ((∀ j, ContDiff ℝ 1 (test j)) ∧ Joined test ∧
    ∀ {a}, ∀ ha : Fits o a, OuterZero (E.run ha) test)
  coefficients : Fin 5 → ℝ
  work : ℝ

def whole (c : Fin 5 → ℝ) (w : ℝ) : Meter E := ⟨ones,Or.inl rfl,c,w⟩

def reversibleTotal (m : Meter E) :=
  if m.test = ones then (Solution.ledger d (E.run ha)).work
  else (∫ z in (E.run ha).box, Solution.compression d (E.run ha) m.test z) +
    Solution.surface d (E.run ha) m.test

def value (m : Meter E) :=
  (∑ i, m.coefficients i * Solution.heating d (E.run ha) m.test i) +
    m.work * reversibleTotal d E ha m

def coefficient (m : Meter E) := (m.coefficients 0 - m.work)*incidentWeight o E.start m.test

theorem visible (j : Channel) (r i : Bool) (z : X) :
    j.flow (Solution.field d (E.run ha) r i z) = j.flow (Solution.field d (E.run hb) r i z) := by
  rw [←Solution.all_currents,←Solution.all_currents d (E.run hb),same_capture d E ha hb]

theorem pairing_fixed (j : Channel) (φ : Bool → Scalar) :
    Solution.pairing d (E.run ha) φ j = Solution.pairing d (E.run hb) φ j := by
  funext z
  rw [Solution.pairing,Solution.pairing]
  apply congrArg four
  funext r i
  apply congrArg (fun C => Wedge.work (φ r) C z)
  funext l p
  exact congrFun (congrFun (visible d E ha hb j r i p) l) p

theorem energy_fixed (m : Meter E) :
    reversibleTotal d E hb m + (∑ i, Solution.heating d (E.run hb) m.test i) =
    reversibleTotal d E ha m + (∑ i, Solution.heating d (E.run ha) m.test i) := by
  unfold reversibleTotal
  split
  · rename_i h
    obtain ⟨p,q,r⟩ := same_balance d E ha hb
    rw [h,Solution.totals d (E.run hb) (E.valid hb),Solution.totals d (E.run ha) (E.valid ha),
      Fin.sum_univ_five,Fin.sum_univ_five]
    have H {a : Fluid} (h : Fits o a) := (Solution.five d (E.run h) (E.valid h)).1
    simp [Balance.heats]
    linarith only [p,q,r,H ha,H hb]
  rename_i h
  obtain ⟨hp,hc,hs⟩ := m.allowed.resolve_left h
  have A := (Solution.mechanical d (E.run ha) m.test (E.valid ha) hp hc (hs ha)).2.2.2
  have C := (Solution.mechanical d (E.run hb) m.test (E.valid hb) hp hc (hs hb)).2.2.2
  rw [pairing_fixed d E ha hb] at A
  rw [E.same_box] at A C
  rw [E.same_box,E.same_box]
  linarith only [A,C]

theorem heat_direction (φ : Bool → Scalar) (i : Fin 5) :
    Solution.heating d (E.run hb) φ i - Solution.heating d (E.run ha) φ i =
      if i = 0 then incidentWeight o E.start φ * (b.heat o.d - a.heat o.d) else 0 := by
  have p := common_matched B ha hb
  have q := shared_matched E ha hb
  split
  · subst i
    exact p.heat_gap q ha hb rfl rfl d φ
  rename_i hi
  exact sub_eq_zero.mpr (p.nonshock q d φ i hi).symm

theorem rank_one (m : Meter E) :
    value d E hb m - value d E ha m = coefficient E m * (b.heat o.d - a.heat o.d) := by
  have hw : reversibleTotal d E hb m - reversibleTotal d E ha m =
      -(incidentWeight o E.start m.test * (b.heat o.d - a.heat o.d)) := by
    have h := energy_fixed d E ha hb m
    have he : (∑ i, Solution.heating d (E.run hb) m.test i) -
        (∑ i, Solution.heating d (E.run ha) m.test i) =
        incidentWeight o E.start m.test * (b.heat o.d - a.heat o.d) := by
      rw [←Finset.sum_sub_distrib]
      simp [heat_direction d E ha hb]
    linarith only [h,he]
  rw [value,value,add_sub_add_comm,←Finset.sum_sub_distrib,←mul_sub,hw]
  simp only [←mul_sub,heat_direction d E ha hb]
  simp [coefficient]
  ring

end Kasumi.Impact.Inference
#print axioms Kasumi.Impact.Inference.visible
#print axioms Kasumi.Impact.Inference.pairing_fixed
#print axioms Kasumi.Impact.Inference.energy_fixed
#print axioms Kasumi.Impact.Inference.heat_direction
#print axioms Kasumi.Impact.Inference.rank_one
