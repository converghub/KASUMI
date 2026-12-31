import ImpactQuadraticRow

/-! At a closed point that cannot be made strict, a positive circuit blocks improvement. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace


variable {ι : Type*} {Z : ι → Row} {u : ℝ} {r : Quote}

def Feasible (Z : ι → Row) (u : ℝ) (r : Quote) := ∀ i, 0 ≤ eval (Z i) u r
def Strict (Z : ι → Row) (u : ℝ) := ∃ r, ∀ i, 0 < eval (Z i) u r
def Boundary (Z : ι → Row) (u : ℝ) (r : Quote) := Feasible Z u r ∧ ¬ Strict Z u

theorem inward (z : Row) (v : Quote) (he : 0 ≤ eval z u r)
    (hd : 0 < eval z u r + v.1 * gx z r + v.2 * gy z r) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < eval z u (r+a • v) := by
  have h : Continuous (fun a => eval z u r + v.1 * gx z r + v.2 * gy z r - a*z.k/2*normSq v) :=
    by fun_prop
  have hp : ∀ᶠ a in 𝓝 (0 : ℝ), 0 < eval z u r + v.1 * gx z r + v.2 * gy z r - a*z.k/2*normSq v :=
    h.continuousAt.eventually (lt_mem_nhds (by simpa using hd))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 from one_pos)),
    hp.filter_mono nhdsWithin_le_nhds] with a ha hlt hx
  have h1 : 0 ≤ 1-a := sub_nonneg.mpr (le_of_lt hlt)
  have h2 : 0 < a := ha
  rw [expansion z u u r (r+a • v),add_sub_cancel_left]
  have hh := add_pos_of_nonneg_of_pos (mul_nonneg h1 he) (mul_pos h2 hx)
  simp only [normSq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hh ⊢
  linear_combination hh

theorem blocked [Fintype ι] (h : Boundary Z u r) :
    ∃ c, Price.Active (fun i => gx (Z i) r) (fun i => gy (Z i) r) c ∧
      Price.value (fun i => gx (Z i) r) (fun i => gy (Z i) r) (fun i => eval (Z i) u r) c ≤ 0 := by
  by_contra! H
  apply h.2
  obtain ⟨a,b,hv⟩ := (Price.free_iff _ _ _).mpr ((Price.checks_iff _ _ _).mpr H)
  obtain ⟨ε,hε⟩ := (eventually_all.mpr fun i => inward (Z i) (a,b) (h.1 i) (hv i)).exists
  exact ⟨_,hε⟩

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.inward
#print axioms Kasumi.Impact.Envelope.Quadratic.blocked
