import WallLedgerCertificate

/-! A single pair of witnesses controls every linear combination of
kinetic excess and squared velocity error, including weights chosen after
inspection. No additional solve is required. -/

noncomputable section
namespace Kasumi.WallLedger
open Kasumi.PressureWork
variable {V E : Type*} [Fintype V] [Fintype E] (g : Mesh V E)

def offsetMix (r : Report) (α β : ℝ) :=
  α*(2*r.shift+r.A)+β*(2*r.base+r.C)
def mixWidthSq (r : Report) (α β : ℝ) :=
  r.A*(α^2*r.A+2*α*β*r.C+β^2*r.B)

variable {u v h k : Vec E} {p q : Vec V}
  (hu : Cert g u p h) (hz : Cert g (polar u v) q k)

omit [Fintype V] in
theorem combo_square (h k : Vec E) (α β : ℝ) :
    sqN (R g) (α • h+β • k) =
      α^2*sqN (R g) h + 2*α*β*bil (R g) h k + β^2*sqN (R g) k := by
  rw [sq_add,sq_scale,sq_scale,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem cross_mixed (h k : Vec E) (α β : ℝ) :
    (2*(α*lost g h h + β*lost g h k) - (α*sqN (R g) h+β*bil (R g) h k))^2 ≤
      sqN (R g) h*(α^2*sqN (R g) h+2*α*β*bil (R g) h k+β^2*sqN (R g) k) := by
  have hx := cross g h (α • h+β • k)
  rw [combo_square] at hx
  simpa only [lost,sqN,map_add,map_smul,smul_eq_mul] using hx

include hu hz in
theorem all_contrasts (α β : ℝ) :
    let r := read g u v h k p q
    (2*(α*kinetic g u v+β*distanceSq g u v)-offsetMix r α β)^2 ≤ mixWidthSq r α β := by
  dsimp only [offsetMix,mixWidthSq,read]
  rw [kinetic_read g hu,distance_read g hu hz]
  convert cross_mixed g h k α β using 1
  ring

include hu hz in
theorem clipped_contrast (α β : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hwidth : mixWidthSq (read g u v h k p q) α β ≤ t^2) :
    let origin := offsetMix (read g u v h k p q) α β
    (origin-t)/2 ≤ α*kinetic g u v + β*distanceSq g u v ∧
    α*kinetic g u v + β*distanceSq g u v ≤ (origin+t)/2 := by
  have hx := (all_contrasts g hu hz α β).trans hwidth
  have ha := abs_le.mp ((sq_le_sq.mp hx).trans_eq (abs_of_nonneg ht))
  dsimp
  constructor <;> linarith only [ha.1,ha.2]

theorem no_wider {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a*b) ≤ (a+b)/2 := by
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  nlinarith only [sq_nonneg (a-b)]

theorem strictly_narrower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) :
    Real.sqrt (a*b) < (a+b)/2 := by
  refine (no_wider ha hb).lt_of_ne ?_
  intro he
  have hs := Real.sq_sqrt (mul_nonneg ha hb)
  rw [he] at hs
  nlinarith only [hs,sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

theorem cancelled_component (h k : Vec E) (c : ℝ) (ht : k = c • h) :
    lost g h k = c*lost g h h := by
  rw [ht,lost,lost,map_smul,map_smul,smul_eq_mul]

include hu hz in
theorem line_exact (c : ℝ) (ht : k = c • h) :
    distanceSq g u v - c*kinetic g u v = offset g u v p q - c*drift g u v p := by
  rw [kinetic_read g hu,distance_read g hu hz,cancelled_component g h k c ht]
  ring

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.combo_square
#print axioms Kasumi.WallLedger.cross_mixed
#print axioms Kasumi.WallLedger.all_contrasts
#print axioms Kasumi.WallLedger.clipped_contrast
#print axioms Kasumi.WallLedger.no_wider
#print axioms Kasumi.WallLedger.strictly_narrower
#print axioms Kasumi.WallLedger.cancelled_component
#print axioms Kasumi.WallLedger.line_exact
