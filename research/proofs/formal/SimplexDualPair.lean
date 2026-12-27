import SimplexSphere

/-! Inverse-mobility pairing on outward face occurrences. A functional
can have separate weights on the two copies of every interior face.
Their signed difference is the dual flux before pressure projection. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {C : Type} [Fintype C] [DecidableEq C] {π : Pairs C I}
  {W r t D : Occurrence C I → ℝ} {p : C → ℝ}

def fluxPair (π : Pairs C I) (W u v : Occurrence C I → ℝ) :=
  (∑ z, edgeWeight π z * u z * v z / W z) / 2

def readout (L v : Occurrence C I → ℝ) := ∑ z, L z * v z

def dualRaw (π : Pairs C I) (W L : Occurrence C I → ℝ) (z : Occurrence C I) :=
  W z * (if π z = z then L z else L z - L (π z))

omit [Fintype I] [Fintype C] in
theorem dual_signed (g : Grounded π W) (L : Occurrence C I → ℝ) :
    Signed π (dualRaw π W L) := by
  intro z hz
  simp only [dualRaw,g.symmetric,g.pair,if_neg hz,if_neg (Ne.symm hz)]
  ring

omit [DecidableEq I] [DecidableEq C] in
theorem readout_sub (L u v : Occurrence C I → ℝ) :
    readout L (u-v) = readout L u - readout L v := by
  simp [readout,mul_sub,sum_sub_distrib]

theorem dual_functional (hu : Feasible π W 0 D) (L : Occurrence C I → ℝ) :
    fluxPair π W (dualRaw π W L) D = readout L D := by
  have he (z : Occurrence C I) :
      edgeWeight π z * dualRaw π W L z * D z / W z =
        L z * D z + L (π z) * D (π z) := by
    by_cases hz : π z = z
    · by_cases hw : W z = 0
      · simp [hz,hw,hu.2.2 z hw]
      rw [dualRaw,edgeWeight,if_pos hz,if_pos hz,hz]
      field_simp
      ring
    have ht := eq_neg_of_add_eq_zero_right (hu.1 z hz)
    by_cases hw : W z = 0
    · simp [ht,hu.2.2 z hw,hw]
    rw [dualRaw,edgeWeight,if_neg hz,if_neg hz,ht]
    field_simp
    ring
  simp only [fluxPair,he,sum_add_distrib,Equiv.sum_comp π (fun z => L z * D z),readout]
  ring

theorem pair_projection (hu : Feasible π W 0 D) (r : Occurrence C I → ℝ) (q : C → ℝ) :
    fluxPair π W (projected π W r q) D = fluxPair π W r D := by
  have hh := graph_adjoint hu.1 q
  rw [hu.2.1] at hh
  simp only [Pi.zero_apply,mul_zero,sum_const_zero] at hh
  have he (z : Occurrence C I) :
      edgeWeight π z * projected π W r q z * D z / W z =
        edgeWeight π z * r z * D z / W z - edgeWeight π z * jumps π q z * D z := by
    by_cases hw : W z = 0
    · simp [hw,hu.2.2 z hw]
    rw [projected,Pi.sub_apply,correction]
    field_simp
    ring
  simp only [fluxPair,he,sum_sub_distrib,hh,sub_zero]

omit [DecidableEq I] [Fintype C] [DecidableEq C] in
theorem feasible_gap {u : Occurrence C I → ℝ}
    (ht : Feasible π W r t) (hu : Feasible π W r u) :
    Feasible π W 0 (t-u) := by
  refine ⟨signed_sub ht.1 hu.1,?_,fun z hz => ?_⟩
  · rw [net_sub,ht.2.1,hu.2.1,sub_zero]
  · rw [Pi.sub_apply,ht.2.2 z hz,hu.2.2 z hz,sub_self,Pi.zero_apply]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.dual_signed
#print axioms Kasumi.Simplex.readout_sub
#print axioms Kasumi.Simplex.dual_functional
#print axioms Kasumi.Simplex.pair_projection
#print axioms Kasumi.Simplex.feasible_gap
