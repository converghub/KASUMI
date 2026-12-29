import ImpactTwinHeat
import ImpactBody

/-! The material labels and plate motion are shared. On a window
starting no earlier than the thermal initialization, both runs have
positive temperature and satisfy the same classes of weak tests. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Wedge Film MeasureTheory

variable {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}

namespace Common

theorem motion (p : Common S T) (d : Setup) : Solution.motion d S = Solution.motion d T := by
  rw [Solution.motion,Solution.motion,p.depth,p.solid,p.speed,p.time]

theorem faces (p : Common S T) :
    Solution.wall S = Solution.wall T ∧ Solution.front S = Solution.front T := by
  constructor <;> funext t <;> simp only [Solution.wall,Solution.front,p.depth,p.solid,p.speed,p.time]

end Common

namespace Shared

theorem probe_eq (w : Shared u v) : probe u = probe v := by
  funext j z
  simp only [probe,Window.probe,w.start,w.finish,w.left,w.right]

theorem test (w : Shared u v) (φ : Bool → Scalar) : OuterZero u φ ↔ OuterZero v φ := by
  rw [OuterZero,OuterZero,w.start,w.finish,w.left,w.right]

end Shared

theorem positive_weight (ha : Fits o a) (hs : S.gas = incident o a) (u : Window S) :
    0 < incidentWeight o u.start (probe u) := by
  have hx : S.gas.s = o.speed := (congrArg Incident.s hs).trans ha.s
  obtain ⟨t,ht,he⟩ := exists_between u.early
  have hh : (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 := by norm_num
  have hp (j : Bool) : 0 < span u.start 0 (path 0 0 S.gas.s) (probe u j) := by
    apply span_positive_at _ (probe_smooth u j).continuous (probe_nonneg u j) ![t,1/2,1/2]
      ⟨ht,he⟩ hh hh
    refine probe_pos u j ⟨ht,he.trans (S.time_pos.trans u.late),?_,?_,hh.1,hh.2,hh⟩
    · change u.left < pos (path 0 0 S.gas.s) t
      rw [path_pos,zero_add,sub_zero]
      exact u.initial.trans_lt (mul_lt_mul_of_pos_left ht S.gas.speed_pos)
    change pos (path 0 0 S.gas.s) t < u.right
    rw [path_pos,zero_add,sub_zero]
    exact (mul_neg_of_pos_of_neg S.gas.speed_pos he).trans (S.deep.trans u.right_gt)
  rw [incidentWeight,←hx]
  exact mul_pos zero_lt_two (add_pos (hp false) (hp true))

namespace Common

theorem probe_gap (p : Common S T) (w : Shared u v) (ha : Fits o a) (hb : Fits o b)
    (hs : S.gas = incident o a) (ht : T.gas = incident o b)
    (hg : a.g.γ < b.g.γ) (d : Setup) :
    Solution.heating d u (probe u) 0 < Solution.heating d v (probe v) 0 := by
  rw [←w.probe_eq,←sub_pos,p.heat_gap w ha hb hs ht]
  exact mul_pos (positive_weight ha hs u) (sub_pos.mpr (ha.heat_strict hb hg))

end Common

/-- Physical and weak balances on one actual film. -/
structure Laws (d : Setup) {S : Stack} (u : Window S) : Prop where
  oriented : S.Oriented
  thermal : d.start ≤ u.start
  local_system : ∀ j z, z ∈ u.box → System (Solution.pair d u j z) z
  positive : ∀ j i z, z ∈ u.box →
    0 < (Solution.field d u j i z).ρ z ∧ 0 < (Solution.field d u j i z).θ z
  water : ∀ j i z, z ∈ u.box → S.material z = .liquid →
    Solution.waterLaw d j z S.liquid (Solution.field d u j i z) (Solution.relative d u j z)
  deformation : ∀ j i z, z ∈ u.box → S.material z = .solid → z 1 ≠ Solution.front S (z 0) →
    let B := Solution.field d u j i z
    ∃! Y : Vec, S.depth < Y 0 ∧ Solution.motion d S (z 0) Y = Solution.position j z ∧
      HasDerivAt (fun t => Solution.motion d S t Y) (B.v z) (z 0) ∧
      ∃ L : Vec →L[ℝ] Vec, HasFDerivAt (Solution.motion d S (z 0)) L Y ∧
        ∀ m k, L (Pi.single k 1) m = B.F z m k
  weak : ∀ (φ : Bool → Scalar) (c : Channel), (∀ r, ContDiff ℝ 1 (φ r)) →
    Joined φ → OuterZero u φ →
    (∫ z in u.box, Solution.pairing d u φ c z) +
      c.weight * ((∫ z in u.box, Solution.compression d u φ z) +
        Solution.surface d u φ + ∑ l, Solution.heating d u φ l) = 0
  entropy : ∀ φ : Bool → Scalar, (∀ r, ContDiff ℝ 1 (φ r)) → Joined φ → OuterZero u φ →
    (∫ z in u.box, Solution.entropy d u φ z) + ∑ l, Solution.production d u φ l = 0
  sign : ∀ φ : Bool → Scalar, Joined φ → (∀ r z, 0 ≤ φ r z) →
    (∀ l, 0 ≤ Solution.heating d u φ l) ∧ (∀ l, 0 ≤ Solution.production d u φ l)
  probe : (∀ l, 0 < Solution.heating d u (Film.probe u) l) ∧
    (∀ l, 0 < Solution.production d u (Film.probe u) l) ∧
    (∫ z in u.box, Solution.entropy d u (Film.probe u) z) < 0
  closed : Balance.Closed (Solution.ledger d u)
  totals : ∀ i, 0 < Balance.heats (Solution.ledger d u) i

theorem laws (d : Setup) (u : Window S) (h : S.Oriented) (ht : d.start ≤ u.start) :
    Laws d u := by
  refine ⟨h,ht,fun j z hz => (Solution.local_solution d u j false z h hz).1,
    fun j i z hz => ?_,fun j i z hz hl => (Solution.liquid d u j i z hz hl).2.2,
    fun j i z => Solution.deformation d u j i z h,
    fun φ c hp hc hs => (Solution.balance d u φ h c hp hc hs).2,
    fun φ hp hc hs => (Solution.second d u φ h ht hp hc hs).2,
    fun φ hc hp => ⟨Solution.heat_nonneg d u φ h hp,Solution.second_nonneg d u φ h ht hc hp⟩,
    Solution.strict d u h ht,Solution.five d u h,Solution.strictly_positive d u h⟩
  have hp := Solution.physical d u j i z h ht hz
  exact ⟨hp.1,hp.2.1⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.Common.motion
#print axioms Kasumi.Impact.Echo.Common.faces
#print axioms Kasumi.Impact.Echo.Shared.probe_eq
#print axioms Kasumi.Impact.Echo.Shared.test
#print axioms Kasumi.Impact.Echo.positive_weight
#print axioms Kasumi.Impact.Echo.Common.probe_gap
#print axioms Kasumi.Impact.Echo.laws
