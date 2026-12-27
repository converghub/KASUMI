import MomentPeano

/-! A real mean value theorem for the leading coefficient of an interpolant. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

theorem between_nodes (hD : Chain a (N+1) D)
    (m i : ℕ) (hi : i+m=N) (p : ℝ[X]) (U : Finset ℝ)
    (hp : p.natDegree≤m) (hU : m<U.card)
    (hu : ∀ z ∈ U, z ∈ Ioo a.lo a.hi ∧ D i z=p.eval z) :
    ∃ z ∈ Ioo a.lo a.hi, (i.factorial:ℝ)*m.factorial*p.coeff m=
      (-1:ℝ)^m*N.factorial*D N z := by
  induction m generalizing i p U with
  | zero =>
    rw [Nat.add_zero] at hi
    subst i
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hU
    refine ⟨z,(hu _ hz).1,?_⟩
    have he := (hu z hz).2
    rw [eq_C_of_natDegree_le_zero hp,eval_C] at he
    simp [he]
  | succ m ih =>
    let k : ℝ := -((i:ℝ)+1)
    let q := C k⁻¹ * p.derivative
    have hk : k≠0 := neg_ne_zero.mpr (by positivity)
    have hq : q.natDegree ≤ m :=
      (natDegree_C_mul_le ..).trans ((natDegree_derivative_le _).trans (by omega))
    let f := fun z => D i z - p.eval z
    let g := fun z => k*D (i+1) z-p.derivative.eval z
    have hd (x : ℝ) (hx : x ∈ Ioo a.lo a.hi) : HasDerivAt f (g x) x :=
      (hD i (by omega) x (Ioo_subset_Icc_self hx)).hasDerivAt.sub (p.hasDerivAt x)
    obtain ⟨V,hV,hv⟩ := rolled hd (U:=U) fun x hx =>
      ⟨(hu x hx).1,sub_eq_zero.mpr (hu x hx).2⟩
    obtain ⟨z,hz,he⟩ := ih (i+1) (by omega) q V hq (by omega) (by
      intro z hz
      obtain ⟨h₁,h₂⟩ := hv z hz
      refine ⟨h₁,?_⟩
      rw [show q = _ from rfl,eval_mul,eval_C]
      exact (inv_mul_cancel_left₀ hk _).symm.trans (congrArg (fun u : ℝ => k⁻¹ * u) (sub_eq_zero.mp h₂)))
    refine ⟨z,hz,?_⟩
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    unfold q k at he
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,coeff_C_mul,coeff_derivative,inv_neg] at he
    field_simp at he
    apply mul_left_cancel₀ (by positivity : (i:ℝ)+1≠0)
    linarith only [he]

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.between_nodes
