import SimplexSphere

/-! A balanced witness can be obtained without the pressure solve.
Route one unit from each cell to a reachable reservoir. A single
linear combination removes every cell imbalance. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {C : Type} [Fintype C] [DecidableEq C] {π : Pairs C I}
  {W r t : Occurrence C I → ℝ} {p q : C → ℝ}

def faceAtom (z y : Occurrence C I) : ℝ := if y = z then 1 else 0

def arc (π : Pairs C I) (z y : Occurrence C I) :=
  if π y = y then faceAtom z y else faceAtom z y - faceAtom z (π y)

def unitCell (i c : C) : ℝ := if c = i then 1 else 0

def Route (π : Pairs C I) (W : Occurrence C I → ℝ) (i : C) (r : Occurrence C I → ℝ) :=
  Signed π r ∧ net r = unitCell i ∧ ∀ z, W z = 0 → r z = 0

omit [Fintype C] in
theorem net_atom (z : Occurrence C I) : net (faceAtom z) = unitCell z.1 := by
  obtain ⟨i,f⟩ := z
  funext c
  rw [net,← show ∑ g, localRates (faceAtom (i,f)) c g =
    incidence (localRates (faceAtom (i,f)) c) from Fintype.sum_option _]
  by_cases h : c = i
  · subst c; simp [localRates,faceAtom,unitCell]
  · simp [localRates,faceAtom,unitCell,h]

omit [Fintype I] [Fintype C] in
theorem arc_signed (g : Grounded π W) (z : Occurrence C I) : Signed π (arc π z) := by
  intro y h
  simp [arc,g.pair,h,Ne.symm h]

omit [Fintype I] [Fintype C] in
theorem arc_fixed (g : Grounded π W) {z : Occurrence C I} (h : 0 < W z)
    (y : Occurrence C I) (hy : W y = 0) : arc π z y = 0 := by
  have h₁ : y ≠ z := by intro he; rw [he] at hy; exact h.ne' hy
  have h₂ : π y ≠ z := by intro he; rw [← he,g.symmetric,hy] at h; exact lt_irrefl _ h
  simp [arc,faceAtom,h₁,h₂]

omit [Fintype I] [Fintype C] in
theorem arc_outlet {z : Occurrence C I} (hz : π z = z) :
    arc π z = faceAtom z := by
  funext y
  by_cases h : π y = y
  · simp [arc,h]
  have h₁ : π y ≠ z := by
    intro he
    exact h (he.trans (π.injective (he.trans hz.symm)).symm)
  simp [arc,h,faceAtom,h₁]

omit [Fintype I] [Fintype C] in
theorem arc_internal (g : Grounded π W) {z : Occurrence C I} (hz : π z ≠ z) :
    arc π z = faceAtom z - faceAtom (π z) := by
  funext y
  have he : π y = z ↔ y = π z := by
    constructor
    · intro he; rw [← he,g.pair]
    · intro he; rw [he,g.pair]
  by_cases h : π y = y
  · have h₁ : y ≠ π z := by
      intro e
      exact hz (e.symm.trans (π.injective (h.trans e)))
    simp [arc,h,faceAtom,h₁]
  · simp [arc,h,faceAtom,he]

omit [Fintype C] in
theorem route_exists (g : Grounded π W) (i : C) : ∃ v, Route π W i v := by
  induction g.path i with
  | outlet z hw h =>
    exact ⟨arc π z,arc_signed g _,by rw [arc_outlet h,net_atom],arc_fixed g hw⟩
  | step z hw h _ ih =>
    obtain ⟨v,hv,hnet,hfix⟩ := ih
    refine ⟨arc π z + v,signed_add (arc_signed g _) hv,?_,fun y hy => ?_⟩
    · rw [net_add,arc_internal g h,net_sub,net_atom,net_atom,hnet,sub_add_cancel]
    · rw [Pi.add_apply,arc_fixed g hw y hy,hfix y hy,add_zero]

def repair (r : Occurrence C I → ℝ) (v : C → Occurrence C I → ℝ) (z : Occurrence C I) :=
  r z - ∑ i, net r i * v i z

omit [DecidableEq I] in
theorem repair_feasible (hr : Signed π r) {v : C → Occurrence C I → ℝ}
    (hv : ∀ i, Route π W i (v i)) : Feasible π W r (repair r v) := by
  refine ⟨fun z h => ?_,funext fun c => ?_,fun z hw => ?_⟩
  · rw [repair,repair,sub_add_sub_comm,hr z h,← sum_add_distrib]
    simp only [← mul_add,show ∀ i, v i z + v i (π z) = 0 from fun i => (hv i).1 z h,
      mul_zero,sum_const_zero,sub_zero]
  · have he (i : C) : ∑ f, v i (c,f) = unitCell i c :=
      (Fintype.sum_option (localRates (v i) c)).trans (congrFun (hv i).2.1 c)
    have hx : ∑ f, r (c,f) = net r c := Fintype.sum_option (localRates r c)
    rw [net,← show ∑ g, localRates (repair r v) c g =
      incidence (localRates (repair r v) c) from Fintype.sum_option _]
    simp only [localRates,repair,sum_sub_distrib,hx]
    rw [sum_comm (f := fun f i => net r i * v i (c,f))]
    simp [← mul_sum,he,unitCell]
  · simp [repair,show ∀ i, v i z = 0 from fun i => (hv i).2.2 z hw]

theorem repaired_pressure (g : Grounded π W) (hr : Signed π r) (q : C → ℝ)
    {v : C → Occurrence C I → ℝ} (hv : ∀ i, Route π W i (v i)) :
    Feasible π W r (repair (projected π W r q) v) := by
  have h := repair_feasible (projected_signed g hr q) hv
  exact ⟨h.1,h.2.1,fun z hw => (h.2.2 z hw).trans (projected_fixed π q r hw)⟩

end Kasumi.Simplex

#print axioms Kasumi.Simplex.net_atom
#print axioms Kasumi.Simplex.arc_signed
#print axioms Kasumi.Simplex.arc_fixed
#print axioms Kasumi.Simplex.arc_outlet
#print axioms Kasumi.Simplex.arc_internal
#print axioms Kasumi.Simplex.route_exists
#print axioms Kasumi.Simplex.repair_feasible
#print axioms Kasumi.Simplex.repaired_pressure
