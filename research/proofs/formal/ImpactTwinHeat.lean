import ImpactTwinGas

/-! The entire spatial and temporal information in each of the four
nonshock heating measures is common to the two runs. Their remaining
difference is a signed measure on the original incident front only.
Both matched and mismatched receivers are included. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Wedge Film MeasureTheory

variable {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}

theorem common_matched (B : Bench o) (ha : Fits o a) (hb : Fits o b) :
    Common (B.data ha) (B.data hb) :=
  ⟨rfl,rfl,rfl,(B.transmission ha).trans (B.transmission hb).symm⟩

theorem shared_matched {B : Bench o} (E : Study B) (ha : Fits o a) (hb : Fits o b) :
    Shared (E.run ha) (E.run hb) := ⟨rfl,rfl,rfl,rfl⟩

namespace Common

variable (p : Common S T) (w : Shared u v) (d : Setup) (φ : Bool → Scalar)
include p w

theorem slip_eq : Solution.slip d u φ = Solution.slip d v φ := by
  simp only [Solution.slip,Release.throughout,Release.early,timeline,slipLoss,
    waiting,Film.crossing,coupled,Release.upstream,Film.water,
    p.delta,p.time,p.liquid,p.depth,p.water,p.travel_eq,p.return_eq,p.support_eq w,
    p.moving_eq w,p.ahead_eq w,reverseLine,p.load,w.start,w.finish]

omit p in
theorem integral_eq (F : Mixture Bool → Scalar)
    (h : ∀ j z, z ∈ u.box → F (Solution.pair d u j z) z = F (Solution.pair d v j z) z) :
    (∫ z in u.box, Solution.tested d u φ F z) =
    (∫ z in v.box, Solution.tested d v φ F z) := by
  rw [←w.box]
  apply setIntegral_congr_fun (by rw [u.box_eq]; exact measurableSet_Icc)
  intro z hz
  simp only [Solution.tested,both,h false z hz,h true z hz]

theorem nonshock (i : Fin 5) (hi : i ≠ 0) :
    Solution.heating d u φ i = Solution.heating d v φ i := by
  fin_cases i
  · exact (hi rfl).elim
  · exact integral_eq w d φ drag (fun j _ hz => (p.bulk_eq w d j hz).1)
  · exact integral_eq w d φ (fun m => loss m false) (fun j _ hz => (p.bulk_eq w d j hz).2 false)
  · exact integral_eq w d φ (fun m => loss m true) (fun j _ hz => (p.bulk_eq w d j hz).2 true)
  exact p.slip_eq w d φ

theorem four_totals (h : S.Oriented) :
    let m := Solution.ledger d u
    let n := Solution.ledger d v
    m.drag = n.drag ∧ m.fluid = n.fluid ∧ m.solid = n.solid ∧ m.slip = n.slip := by
  have e (i : Fin 5) (hi : i ≠ 0) := p.nonshock w d ones i hi
  simp only [Solution.totals d u h,Solution.totals d v (p.oriented.mp h)] at e
  exact ⟨e 1 (by decide),e 2 (by decide),e 3 (by decide),e 4 (by decide)⟩

end Common

def incidentWeight (o : Shot) (start : ℝ) (φ : Bool → Scalar) :=
  2 * both fun j => span start 0 (path 0 0 o.speed) (φ j)

theorem weight_one (o : Shot) {start : ℝ} (hs : start < 0) :
    incidentWeight o start ones = 4 * (-start) := by
  simp only [incidentWeight,both,ones,span_one hs.le]
  ring

namespace Common

variable (p : Common S T) (w : Shared u v)
  (ha : Fits o a) (hb : Fits o b) (hs : S.gas = incident o a) (ht : T.gas = incident o b)
include p ha hb hs ht

theorem compression_unique (h : o.d < S.water.d) : a = b := by
  have hy := p.transmitted_equal
  rw [hs,ht,←p.liquid] at hy
  have he := (star_equal _).mp hy
  rw [Stack.water,hs] at h
  rcases lt_trichotomy a.g.γ b.g.γ with h'|h'|h'
  · exact ((compression_strict ha hb h' h).ne he).elim
  · exact ha.unique hb h'
  exact ((compression_strict hb ha h' h).ne he.symm).elim

include w

theorem localized (ψ : Scalar) :
    v.heat ψ - u.heat ψ =
      span u.start 0 (path 0 0 o.speed) ψ * (b.heat o.d - a.heat o.d) := by
  rw [u.localization,v.localization]
  by_cases h : S.water.d ≤ o.d
  · have h' : T.water.d ≤ o.d := by rw [←p.water]; exact h
    have i : S.gas.delta S.liquid.load ≤ 0 :=
      sub_nonpos.mpr (h.trans_eq (congrArg Incident.d hs).symm)
    have k : T.gas.delta T.liquid.load ≤ 0 :=
      sub_nonpos.mpr (h'.trans_eq (congrArg Incident.d ht).symm)
    have hx : S.gas.s = o.speed := (congrArg Incident.s hs).trans ha.s
    have hy : T.gas.s = o.speed := (congrArg Incident.s ht).trans hb.s
    rw [(S.gas.no_source _ i).2,(T.gas.no_source _ k).2,hx,hy,mul_zero,mul_zero,
      add_zero,add_zero]
    simp only [w.start,w.finish,p.time,p.depth,p.water,p.load,p.liquid,hs,ht,incident]
    ring
  have eq := p.compression_unique ha hb hs ht (lt_of_not_ge h)
  simp only [w.start,w.finish,p.time,p.depth,p.water,p.load,p.liquid,hs,ht,eq,sub_self,mul_zero]

theorem heat_gap (d : Setup) (φ : Bool → Scalar) :
    Solution.heating d v φ 0 - Solution.heating d u φ 0 =
      incidentWeight o u.start φ * (b.heat o.d - a.heat o.d) := by
  change 2 * (v.heat (φ false) + v.heat (φ true)) -
    2 * (u.heat (φ false) + u.heat (φ true)) = _
  rw [incidentWeight,both]
  linear_combination 2 * p.localized w ha hb hs ht (φ false) +
    2 * p.localized w ha hb hs ht (φ true)

theorem totals_gap (d : Setup) (h : S.Oriented) :
    (Solution.ledger d v).front - (Solution.ledger d u).front =
      4 * (-u.start) * (b.heat o.d - a.heat o.d) := by
  have e := p.heat_gap w ha hb hs ht d ones
  rw [weight_one o u.early,Solution.totals d u h,Solution.totals d v (p.oriented.mp h)] at e
  exact e

theorem strict (d : Setup) (h : S.Oriented) (hg : a.g.γ < b.g.γ) :
    (Solution.ledger d u).front < (Solution.ledger d v).front := by
  rw [←sub_pos,p.totals_gap w ha hb hs ht d h]
  exact mul_pos (mul_pos (by norm_num) (neg_pos.mpr u.early))
    (sub_pos.mpr (ha.heat_strict hb hg))

end Common

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.common_matched
#print axioms Kasumi.Impact.Echo.shared_matched
#print axioms Kasumi.Impact.Echo.Common.slip_eq
#print axioms Kasumi.Impact.Echo.Common.integral_eq
#print axioms Kasumi.Impact.Echo.Common.nonshock
#print axioms Kasumi.Impact.Echo.Common.four_totals
#print axioms Kasumi.Impact.Echo.weight_one
#print axioms Kasumi.Impact.Echo.Common.compression_unique
#print axioms Kasumi.Impact.Echo.Common.localized
#print axioms Kasumi.Impact.Echo.Common.heat_gap
#print axioms Kasumi.Impact.Echo.Common.totals_gap
#print axioms Kasumi.Impact.Echo.Common.strict
