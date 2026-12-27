import GrainExchangePacket

noncomputable section
namespace Kasumi.GrainExchange
open Finset
open RigidInterface (V dot cross dot_add dot_sub dot_smul comm dual positive)

variable {B C F : Type*} [Fintype B] [Fintype C] [Fintype F]
variable (a : Exchange B C F) (u : F → ℝ) (z : B → Motion)

/-! A local certificate for a simultaneous update. Compute the loads
before accepting or rejecting any markers. Every marker test depends only
on its own (already rounded) deposits and fixed input data. -/

variable (r : C → ℝ) (A : C → Point B → V)
def markerWork (q : Point B) :=
  ∑ i, dot (cellVelocity a.grid u i - siteVelocity a.body z q) (A i q)
def markerCharge (q : Point B) :=
  ∑ i, (1 + r i / a.cell i) * edgeCost a A i q
def markerMargin (q : Point B) := 2 * markerWork a u z A q - markerCharge a r A q
def Pays (q : Point B) := markerCharge a r A q / 2 ≤ markerWork a u z A q
def netMargin := ∑ q, markerMargin a u z r A q

omit [Fintype B] in
theorem marker_pays (q : Point B) :
    Pays a u z r A q ↔ 0 ≤ markerMargin a u z r A q := by
  rw [Pays,markerMargin,sub_nonneg,div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]

omit [Fintype B] in
theorem marker_rule (q : Point B) :
    Pays a u z r A q ↔
    (∑ i, (1+r i/a.cell i) *
      (dot (A i q) (A i q) / (a.map.w i q * nodeMass a.body q))) / 2 ≤
      ∑ i, dot (cellVelocity a.grid u i - siteVelocity a.body z q) (A i q) := Iff.rfl

theorem column_charges (h : Supp a A) :
    (∑ q, ∑ i, edgeCost a A i q) =
      (∑ q, markerVariance a A q) + ∑ q, cost (nodeMass a.body q) (columnSum A q) := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun q _ => by rw [marker_variance _ _ h,sub_add_cancel]

theorem row_charges (h : Supp a A) :
    (∑ q, ∑ i, r i / a.cell i * edgeCost a A i q) =
      (∑ i, (depositVariance a A i + loadSurplus a A r i)) +
      ∑ i, cost (a.cell i) (rowSum A i) := by
  rw [sum_comm,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [covered_variance _ _ _ h,sub_add_cancel,mul_sum]

theorem total_charges (h : Supp a A) :
    ∑ q, markerCharge a r A q =
      ((∑ q, markerVariance a A q) + ∑ q, cost (nodeMass a.body q) (columnSum A q)) +
      ((∑ i, (depositVariance a A i + loadSurplus a A r i)) +
        ∑ i, cost (a.cell i) (rowSum A i)) := by
  simp only [markerCharge,add_mul,one_mul,sum_add_distrib]
  rw [column_charges _ _ h,row_charges _ _ _ h,sum_add_distrib]

theorem marker_ledger (hc : Closed a.grid u) (h : Supp a A) :
    depositLoss a u z A =
      netMargin a u z r A +
      (∑ q, markerVariance a A q) +
      (∑ i, (depositVariance a A i + loadSurplus a A r i)) +
      populationGap a.body (columnSum A) + faceGap a.grid a.cell (rowSum A) := by
  rw [deposit_loss _ _ _ _ hc,netMargin]
  simp only [markerMargin,markerWork,sum_sub_distrib,← mul_sum]
  rw [total_charges _ _ _ h,sum_comm (f:=fun q i =>
    dot (cellVelocity a.grid u i - siteVelocity a.body z q) (A i q))]
  ring

theorem marker_lower (hc : Closed a.grid u) (hr : Covers a r) (h : Supp a A) :
    netMargin a u z r A ≤ depositLoss a u z A := by
  rw [marker_ledger _ _ _ r _ hc h]
  have h₁ := sum_nonneg (s:=univ) (fun q _ => marker_variance_nn a A q)
  have h₂ := sum_nonneg (s:=univ) (fun i _ =>
    add_nonneg (deposit_variance_nn a A i) (load_surplus_nn a A r hr i))
  linarith only [h₁,h₂,population_gap_nn a.body (columnSum A),
    face_gap_nn a.grid a.cell (rowSum A) a.pos]

theorem marker_certificate (hc : Closed a.grid u) (hr : Covers a r) (h : Supp a A)
    (hp : ∀ q, Pays a u z r A q) :
    0 ≤ netMargin a u z r A ∧ netMargin a u z r A ≤ depositLoss a u z A ∧
    linearDrift a u z (columnSum A) (rowSum A) = 0 := by
  refine ⟨?_,marker_lower _ _ _ _ _ hc hr h,deposit_conserved _ _ _ _⟩
  exact sum_nonneg fun q _ => (marker_pays _ _ _ _ _ _).mp (hp q)

end Kasumi.GrainExchange
#print axioms Kasumi.GrainExchange.marker_pays
#print axioms Kasumi.GrainExchange.marker_rule
#print axioms Kasumi.GrainExchange.column_charges
#print axioms Kasumi.GrainExchange.row_charges
#print axioms Kasumi.GrainExchange.total_charges
#print axioms Kasumi.GrainExchange.marker_ledger
#print axioms Kasumi.GrainExchange.marker_lower
#print axioms Kasumi.GrainExchange.marker_certificate
