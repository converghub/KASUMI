import MomentContacts

/-! Eliminate the polynomial part of a multiplier relation by repeated real Rolle arguments. No differentiability of the highest entry is required. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {r : ℕ}

theorem descend (hD : Chain a N D) (hc : Cap a D N r) (m i : ℕ) (hi : i+m+1=N)
    (p : ℝ[X]) (U : Finset ℝ) (hp : p.natDegree≤m+r)
    (hu : ∀ z ∈ U, z ∈ Ioo a.lo a.hi ∧ D i z=p.eval z) :
    U.card ≤ m+r+1 := by
  induction m generalizing i p U with
  | zero =>
    rw [Nat.zero_add]
    rw [Nat.zero_add] at hp
    apply hc p U hp
    rw [show N-1=i by omega]
    exact hu
  | succ m ih =>
    let k : ℝ := -((i:ℝ)+1)
    let q := C k⁻¹ * p.derivative
    have hk : k≠0 := neg_ne_zero.mpr (by positivity)
    have hq : q.natDegree ≤ m+r :=
      (natDegree_C_mul_le ..).trans ((natDegree_derivative_le _).trans (by omega))
    let f := fun z => D i z - p.eval z
    let g := fun z => k*D (i+1) z-p.derivative.eval z
    have hd (x : ℝ) (hx : x ∈ Ioo a.lo a.hi) : HasDerivAt f (g x) x :=
      (hD i (by omega) x (Ioo_subset_Icc_self hx)).hasDerivAt.sub (p.hasDerivAt x)
    obtain ⟨V,hV,hv⟩ := rolled hd (U:=U) fun x hx =>
      ⟨(hu x hx).1,sub_eq_zero.mpr (hu x hx).2⟩
    have hw := ih (i+1) (by omega) q V hq (by
      intro z hz
      obtain ⟨h₁,h₂⟩ := hv z hz
      refine ⟨h₁,?_⟩
      rw [show q = _ from rfl,eval_mul,eval_C]
      exact (inv_mul_cancel_left₀ hk _).symm.trans (congrArg (fun u : ℝ => k⁻¹ * u) (sub_eq_zero.mp h₂)))
    omega

theorem count_eq (hD : Chain a N D) (hc : Cap a D N r) (hN : 2≤N) (hK : K=N-1+r)
    (c : Fin K → ℝ) (v : ℝ) (hn : (c,v)≠0) (U : Finset ℝ)
    (hu : ∀ p ∈ U, p ∈ Ioo a.lo a.hi ∧
      (∑ k : Fin K, c k*derivativePower k p)+v*(-D 1 p)=0) : U.card≤K := by
  have hk : 0<K := by omega
  by_cases hz : v=0
  · subst v
    refine pressure_count c 0 U hk hn fun p hp => ?_
    have hh := (hu p hp).1.1
    exact ⟨by linarith only [a.strong,hh],by simpa only [zero_mul,add_zero] using (hu p hp).2⟩
  let Q := C v⁻¹ * combination c
  have hq : Q.natDegree ≤ (N-2)+r := by
    refine (natDegree_C_mul_le ..).trans (natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_))
    refine (natDegree_C_mul_le ..).trans ?_
    rw [natDegree_X_pow]
    omega
  have hv (p : ℝ) (hp : p ∈ U) : p ∈ Ioo a.lo a.hi ∧ D 1 p=Q.eval p := by
    refine ⟨(hu p hp).1,?_⟩
    simp only [Q,combination,eval_mul,eval_C,eval_finset_sum,eval_pow,eval_X,mul_assoc]
    refine (inv_mul_cancel_left₀ hz _).symm.trans (congrArg (fun u : ℝ => v⁻¹ * u) ?_)
    have := (hu p hp).2
    unfold derivativePower at this
    linarith only [this]
  exact (descend hD hc (N-2) 1 (by omega) Q U hq hv).trans (by omega)

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.descend
#print axioms Kasumi.Buried.Moment.count_eq
