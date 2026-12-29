import ThermalData

/-! Exponential sampling at distinct, possibly irregular times. After
normalizing by one exponential, Rolle's theorem eliminates that mode at
the cost of one sample. Normalization of the modal energies supplies the
sample at zero for free. -/
noncomputable section
namespace Kasumi.Thermal
open Finset PhaseAffine

theorem interlacing {n : ℕ} {x : Fin (n+1) → ℝ} (hx : StrictMono x)
    {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t) (hz : ∀ j, f (x j) = 0) :
    ∃ y : Fin n → ℝ, StrictMono y ∧ ∀ j, g (y j) = 0 := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have aux (i : Fin n) : ∃ c ∈ Set.Ioo (x i.castSucc) (x i.succ), g c = 0 :=
    exists_hasDerivAt_eq_zero (hx (Fin.castSucc_lt_succ i)) hfc.continuousOn
      ((hz _).trans (hz _).symm) (fun t _ => h t)
  choose y hy hy' using aux
  refine ⟨y,?_,hy'⟩
  intro i j hij
  exact lt_trans (lt_of_lt_of_le (hy i).2 (hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)))
    (hy j).1

theorem exponential_independence {I : Type*} (s : Finset I) {L : I → ℝ}
    (hL : Function.Injective L) (c : I → ℝ) {n : ℕ} {x : Fin n → ℝ}
    (hx : StrictMono x) (hs : s.card ≤ n)
    (hz : ∀ j, ∑ i ∈ s, c i * Real.exp (L i * x j) = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing n L c with
  | empty => simp
  | @insert a s ha ih =>
    rw [card_insert_of_not_mem ha] at hs
    cases n with
    | zero => omega
    | succ n =>
      let d := fun i => L i - L a
      let f := fun t : ℝ => c a + ∑ i ∈ s, c i * Real.exp (d i * t)
      let g := fun t : ℝ => ∑ i ∈ s, c i * d i * Real.exp (d i * t)
      have hd : Function.Injective d := fun i j h => hL (sub_left_inj.mp h)
      have hf (t : ℝ) : HasDerivAt f (g t) t := by
        refine (HasDerivAt.sum (u:=s) (A:=fun i t => c i * Real.exp (d i * t))
          (A':=fun i => c i * d i * Real.exp (d i * t)) (fun i _ => ?_)).const_add (c a)
        convert (((hasDerivAt_id' t).const_mul (d i)).exp.const_mul (c i)) using 1
        ring
      have hnorm (j : Fin (n+1)) : f (x j) = 0 := by
        have e := congrArg (fun r => r / Real.exp (L a * x j)) (hz j)
        simp only [sum_insert ha,add_div,mul_div_cancel_right₀ _ (Real.exp_pos _).ne',
          zero_div] at e
        simpa [div_eq_mul_inv,sum_mul,mul_assoc,f,d,sub_mul,Real.exp_sub] using e
      obtain ⟨y,hy,hy0⟩ := interlacing hx hf hnorm
      have h' := ih hd (fun i => c i * d i) hy (Nat.le_of_succ_le_succ hs) hy0
      have hcs (i : I) (hi : i ∈ s) : c i = 0 :=
        (mul_eq_zero.mp (h' i hi)).resolve_right
          (sub_ne_zero.mpr (hL.ne (fun h => ha (h ▸ hi))))
      have hca := hnorm 0
      have hcz : ∑ i ∈ s, c i * Real.exp (d i * x 0) = 0 :=
        sum_eq_zero fun i hi => by rw [hcs i hi,zero_mul]
      simp only [f,hcz,add_zero] at hca
      intro i hi
      rcases mem_insert.mp hi with rfl | his
      · exact hca
      exact hcs i his

theorem synthesis {I J : Type*} [Fintype I] [Fintype J] {L : I → ℝ} {t : J → ℝ}
    (hL : Function.Injective L) (ht : ∀ j, 0 < t j) (hd : Function.Injective t)
    (hc : Fintype.card I ≤ Fintype.card J + 1) (f : I → ℝ) :
    PhaseAffine.affine (fun i j => response (L i) (t j)) f := by
  classical
  refine (PhaseAffine.dual _ _).mpr ?_
  rintro c ⟨hs,hv⟩
  let S := insert (0:ℝ) (univ.image t)
  have h0 : 0 ∉ univ.image t := by
    rintro hu
    obtain ⟨j,_,hj⟩ := mem_image.mp hu
    exact (ht j).ne' hj
  have hS : S.card = Fintype.card J + 1 := by
    rw [show S = _ from rfl,card_insert_of_not_mem h0,card_image_of_injective _ hd,card_univ]
  have hi : Function.Injective (fun i => -2 * L i) :=
    fun i j h => hL (mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) h)
  have hz (r : ℝ) (hr : r ∈ S) : (∑ i, c i * Real.exp (-2 * L i * r)) = 0 := by
    rcases mem_insert.mp hr with rfl | h
    · simpa using hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    have hj := hv j
    simpa [dot,response,mul_sub,sum_sub_distrib,hs] using hj
  have he := exponential_independence univ hi c (S.orderEmbOfFin hS).strictMono
    (by simpa using hc) (fun j => hz _ (S.orderEmbOfFin_mem hS j))
  exact sum_eq_zero fun i hi => by rw [he i hi,zero_mul]

end Kasumi.Thermal
#print axioms Kasumi.Thermal.interlacing
#print axioms Kasumi.Thermal.exponential_independence
#print axioms Kasumi.Thermal.synthesis
