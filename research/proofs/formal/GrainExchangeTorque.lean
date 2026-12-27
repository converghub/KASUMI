import GrainExchangeNominal

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! Angular error of a sparse nearest-integer scatter. For a rejected
marker its entire ideal column is also removed in the comparison. -/

variable (b : B → V) (x : C → V) (y : F → V)
variable (J : Point B → V) (e r : C → Point B → V)
def geometryError := ∑ q, cross (site a.body b q - gather a.map x q) (J q)
def torqueRadius (v : V) :=
  ∑ i, ∑ q, dot (magnitudes (cross v (site a.body b q - x i))) (r i q)
def keptJ (keep : Point B → Bool) (q : Point B) := if keep q then J q else 0

theorem direction_bound (h : ∀ i q, Boxed (e i q) (r i q)) (v : V) :
    |dot v (depositAngular a (perturbed a J e) b x - geometryError a b x J)| ≤
      torqueRadius a b x r v := by
  rw [scatter_angle,geometryError,add_sub_cancel_left,torqueRadius,dot_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [dot_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro q _
  rw [dual]
  exact box_dot (h i q) _

omit [Fintype B] in
theorem retain_scatter (keep : Point B → Bool) :
    retain (perturbed a J e) keep = perturbed a (keptJ J keep) (retain e keep) := by
  funext i q
  cases h : keep q <;> simp [retain,perturbed,distributed,keptJ,h]

omit [Fintype B] [Fintype C] in
theorem retain_box (keep : Point B → Bool) (h : ∀ i q, Boxed (e i q) (r i q)) :
    ∀ i q, Boxed (retain e keep i q) (retain r keep i q) := by
  intro i q k
  cases hh : keep q
  · simp [retain,hh]
  · simpa only [retain,hh,if_true] using h i q k

theorem retained_angular (hg : FaceAligned a.grid x y)
    (keep : Point B → Bool) (h : ∀ i q, Boxed (e i q) (r i q)) (v : V) :
    let A := retain (perturbed a J e) keep
    |dot v (angularDrift a u z b y (columnSum A) (rowSum A) -
      geometryError a b x (keptJ J keep))| ≤ torqueRadius a b x (retain r keep) v := by
  dsimp only
  rw [deposit_torque _ _ _ _ _ _ _ hg,retain_scatter]
  exact direction_bound _ _ _ _ _ _ (retain_box _ _ _ h) _

theorem fixed_angular (hg : FaceAligned a.grid x y) (keep : Point B → Bool)
    {L : ℝ} (hL : 0 < L) {W : C → Point B → Bool}
    {eps Y : C → Point B → V} {t : Packets C (Point B)}
    (h : Rounding L W eps Y (distributed a.map J) t) (v : V) :
    let A := decode L (keepTicks t keep)
    |dot v (angularDrift a u z b y (columnSum A) (rowSum A) -
      geometryError a b x (keptJ J keep))| ≤ torqueRadius a b x (retain (radius L W eps) keep) v := by
  have hx := retained_angular a u z b x y J (decode L t - distributed a.map J) _
    hg keep (fixed_error hL h) v
  dsimp only [perturbed] at hx
  rw [add_sub_cancel] at hx
  rw [decode_retain]
  exact hx

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.direction_bound
#print axioms Kasumi.GrainExchange.retain_scatter
#print axioms Kasumi.GrainExchange.retain_box
#print axioms Kasumi.GrainExchange.retained_angular
#print axioms Kasumi.GrainExchange.fixed_angular
