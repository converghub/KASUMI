import ImpactCost

/-! One stopped trajectory, arbitrary compatible exact semi-discrete
and fully implicit histories. The policy need not inspect either hidden
history. The converse concerns the stated error set only. -/
noncomputable section
namespace Kasumi.Impact.Inference
open Coupled Film Shot CompareFV FaceHeat

variable {o : Shot} {B : Bench o}
  (d : Setup) (E : Study B) {I : Type} (p : I → o.Probe)

def feasible (c : Fin 8 → ℝ) (β r s e : ℝ) :=
  let m := margin r s (c 5) (c 6) (c 7)
  m + |cost E c β| * o.radius ≤ e ∨ ∃ i, m + |cost E c β| * o.risk (p i) ≤ e

theorem tube_price {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (c : Fin 8 → ℝ) (β e inc : ℝ) :
    Robust d E p (fun _ h => value d E h (whole E (firstFive c) β)) (total d E inc)
      r s (c 5) (c 6) (c 7) e ↔ feasible E p c β r s e := by
  simpa only [mul_zero,add_zero,feasible,cost] using
    minimax d E p (measured d E (whole E (firstFive c) β)) (constant_total d E inc)
      hr hs (c 5) (c 6) (c 7) e

variable {C F P A : Type*} [Fintype C] [Fintype F] [Fintype P] [Fintype A]
  {g : P → StiffPhase.EOS} {M : Scheme C F P A} {t : ℕ → ℝ}
  {z : ℕ → State C P A} {N : ℕ} {plan : FVTube.Plan C P A}
  (checked : FVTube.Checked g M t N z plan)

def Histories (g : P → StiffPhase.EOS) (M : Scheme C F P A) (t : ℕ → ℝ) (N : ℕ)
    (z : ℕ → State C P A) (plan : FVTube.Plan C P A)
    (q : ℝ → State C P A) (v : ℕ → State C P A) :=
  Trial g M q t v z N E.start E.finish ∧
    (∀ s ∈ Set.Icc E.start E.finish, plan.domain (q s)) ∧ (∀ i, i ≤ N → plan.domain (v i))

include checked in
theorem promote {a : Fluid} (ha : Fits o a)
    {q : ℝ → State C P A} {v : ℕ → State C P A}
    (hv : Histories E g M t N z plan q v) :
    let x := Balance.allocation M q t v z N E.start E.finish (Solution.ledger d (E.run ha))
    let data := FVTube.fromPath g M t N z plan
    CoupledErrors (total d E (increment z N) a ha)
      (FVTube.semiError t N data) (FVTube.beError M t N data) (x 5) (x 6) (x 7) := by
  have h := from_one_path (Solution.five d (E.run ha) (E.valid ha))
    (ordered_time (E.run ha)).le hv.1 checked hv.2.1 hv.2.2
  dsimp only at h
  rw [Solution.storage_change d (E.run ha) (E.valid ha)] at h
  exact h

include checked in
theorem universal (c : Fin 8 → ℝ) (β e : ℝ)
    (h : ∃ q v, Histories E g M t N z plan q v)
    (hf : let data := FVTube.fromPath g M t N z plan
          feasible E p c β (FVTube.semiError t N data) (FVTube.beError M t N data) e) :
    ∃ D : Capture → Policy I, ∀ a, ∀ ha : Fits o a, ∀ y,
      Outputs p a y (D (record d (E.run ha))) →
      ∀ q v, Histories E g M t N z plan q v →
        |y-answer d E M q t v z N c β a ha| ≤ e := by
  obtain ⟨q,v,hv⟩ := h
  obtain ⟨x,hx⟩ := o.exists_exponent
  have h' := promote d E checked (Shot.fits hx) hv
  have hr := (abs_nonneg _).trans h'.1
  have hs := (abs_nonneg _).trans h'.2.1
  obtain ⟨D,hD⟩ := (tube_price d E p hr hs c β e (increment z N)).mpr hf
  refine ⟨D,fun a ha y hy q' v' hv' => ?_⟩
  rw [score_eq]
  exact hD a ha y hy _ _ _ (promote d E checked ha hv')

end Kasumi.Impact.Inference
#print axioms Kasumi.Impact.Inference.tube_price
#print axioms Kasumi.Impact.Inference.promote
#print axioms Kasumi.Impact.Inference.universal
