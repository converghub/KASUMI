import SimplexDomain

/-! Outward incidence on the cell graph. An interior face is represented
twice, with opposite signs. A positive-weight exterior face is connected
to a reservoir at zero pressure. A zero weight fixes its rate. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {C : Type} [Fintype C] [DecidableEq C] {π : Pairs C I}
  {W r t : Occurrence C I → ℝ} {p q : C → ℝ}

def localRates (r : Occurrence C I → ℝ) (c : C) (f : Side I) := r (c,f)
def net (r : Occurrence C I → ℝ) (c : C) := incidence (localRates r c)
def Signed (π : Pairs C I) (r : Occurrence C I → ℝ) :=
  ∀ z, π z ≠ z → r z + r (π z) = 0

def jumps (π : Pairs C I) (p : C → ℝ) (z : Occurrence C I) :=
  if π z = z then p z.1 else p z.1 - p (π z).1

def edgeWeight (π : Pairs C I) (z : Occurrence C I) : ℝ := if π z = z then 2 else 1

def correction (π : Pairs C I) (W : Occurrence C I → ℝ) (p : C → ℝ) (z : Occurrence C I) :=
  W z * jumps π p z

def projected (π : Pairs C I) (W r : Occurrence C I → ℝ) (p : C → ℝ) :=
  r - correction π W p

inductive Reaches (π : Pairs C I) (W : Occurrence C I → ℝ) : C → Prop
  | outlet (z : Occurrence C I) (hw : 0 < W z) (h : π z = z) : Reaches π W z.1
  | step (z : Occurrence C I) (hw : 0 < W z) (h : π z ≠ z) (next : Reaches π W (π z).1) :
      Reaches π W z.1

structure Grounded (π : Pairs C I) (W : Occurrence C I → ℝ) : Prop where
  pair : ∀ z, π (π z) = z
  symmetric : ∀ z, W (π z) = W z
  nonnegative : ∀ z, 0 ≤ W z
  path : ∀ c, Reaches π W c

omit [Fintype I] [Fintype C] in
theorem edgeWeight_pos (π : Pairs C I) (z : Occurrence C I) : 0 < edgeWeight π z := by
  unfold edgeWeight
  split <;> norm_num

omit [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C] in
theorem signed_sub (hr : Signed π r) (ht : Signed π t) : Signed π (r-t) := by
  intro z hz
  simp only [Pi.sub_apply]
  linarith [hr z hz,ht z hz]

omit [Fintype I] [Fintype C] in
theorem correction_signed (g : Grounded π W) (p : C → ℝ) : Signed π (correction π W p) := by
  intro z hz
  simp [correction,jumps,hz,g.pair,g.symmetric,Ne.symm hz]
  ring

omit [Fintype I] [Fintype C] in
theorem projected_signed (g : Grounded π W) (hr : Signed π r) (p : C → ℝ) :
    Signed π (projected π W r p) := signed_sub hr (correction_signed g p)

omit [Fintype I] [Fintype C] in
theorem projected_fixed (π : Pairs C I) (p : C → ℝ) (r : Occurrence C I → ℝ)
    {z : Occurrence C I} (hw : W z = 0) : projected π W r p z = r z := by
  simp [projected,correction,hw]

omit [DecidableEq I] [Fintype C] [DecidableEq C] in
theorem net_sub (r t : Occurrence C I → ℝ) : net (r-t) = net r - net t :=
  funext fun c => incidence_sub (localRates r c) (localRates t c)

omit [DecidableEq I] [DecidableEq C] in
theorem net_test (r : Occurrence C I → ℝ) (p : C → ℝ) :
    ∑ z, p z.1 * r z = ∑ c, p c * net r c := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  change ∑ f, p c * localRates r c f = p c * net r c
  rw [← mul_sum]
  exact congrArg (p c * ·) (Fintype.sum_option (localRates r c))

theorem graph_adjoint (hr : Signed π r) (p : C → ℝ) :
    ∑ z, edgeWeight π z * jumps π p z * r z = 2 * ∑ c, p c * net r c := by
  have he (z : Occurrence C I) :
      edgeWeight π z * jumps π p z * r z = p z.1 * r z + p (π z).1 * r (π z) := by
    by_cases h : π z = z
    · rw [edgeWeight,jumps,if_pos h,if_pos h,h]; ring
    · rw [edgeWeight,jumps,if_neg h,if_neg h,eq_neg_of_add_eq_zero_right (hr z h)]
      ring
  simp only [he,sum_add_distrib]
  rw [Equiv.sum_comp π (fun z => p z.1 * r z),net_test,two_mul]

theorem graph_energy (g : Grounded π W) (p : C → ℝ) :
    ∑ z, edgeWeight π z * W z * jumps π p z ^ 2 = 2 * ∑ c, p c * net (correction π W p) c := by
  rw [← graph_adjoint (correction_signed g p)]
  exact sum_congr rfl fun z _ => by rw [correction]; ring

theorem jump_zero (g : Grounded π W) (h : net (correction π W p) = 0)
    (z : Occurrence C I) (hw : 0 < W z) : jumps π p z = 0 := by
  have he := graph_energy g p
  simp only [h,Pi.zero_apply,mul_zero,sum_const_zero] at he
  have hv := (sum_eq_zero_iff_of_nonneg (fun a _ => mul_nonneg
    (mul_nonneg (edgeWeight_pos π a).le (g.nonnegative a)) (sq_nonneg (jumps π p a)))).mp he z
    (mem_univ z)
  have hn := (mul_pos (edgeWeight_pos π z) hw).ne'
  exact sq_eq_zero_iff.mp ((mul_eq_zero_iff_left hn).mp hv)

theorem graph_kernel (g : Grounded π W) (h : net (correction π W p) = 0) : p = 0 := by
  funext i
  change p i = 0
  induction g.path i with
  | outlet z hw he => simpa only [jumps,if_pos he] using jump_zero g h z hw
  | step z hw he _ ih => simpa only [jumps,if_neg he,ih,sub_zero] using jump_zero g h z hw

end Kasumi.Simplex

#print axioms Kasumi.Simplex.edgeWeight_pos
#print axioms Kasumi.Simplex.signed_sub
#print axioms Kasumi.Simplex.correction_signed
#print axioms Kasumi.Simplex.projected_signed
#print axioms Kasumi.Simplex.projected_fixed
#print axioms Kasumi.Simplex.net_sub
#print axioms Kasumi.Simplex.net_test
#print axioms Kasumi.Simplex.graph_adjoint
#print axioms Kasumi.Simplex.graph_energy
#print axioms Kasumi.Simplex.jump_zero
#print axioms Kasumi.Simplex.graph_kernel
