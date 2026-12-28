import LargeLowerPhase

/-! The comparison is coefficientwise, including each cardinality, not just for independent signs. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset
namespace Phase
open Real
variable {I : Type} [DecidableEq I] {σ : I → I} {i j : I}
    {f : I → ℂ} {g : I → ℝ}

theorem insert_real (U : Finset I) (hi : i ∉ U) (hj : j ∉ U) (hij : i ≠ j)
    (k : ℕ) (hg : g j = -g i) :
    Tilt.Z (insert i (insert j U)) (k+2) g =
      Tilt.Z U (k+2) g + Tilt.Z U k g + (exp (g i)+exp (-g i))*Tilt.Z U (k+1) g := by
  rw [Tilt.add _ (by simp [hi,hij] : i ∉ insert j U),Tilt.add _ hj,Tilt.add _ hj,hg,
    mul_add (exp (g i)),← mul_assoc,← exp_add,add_neg_cancel,exp_zero]
  ring

theorem compare (hs : Function.Involutive σ) (hf : ∀ i, f (σ i) = -f i)
    (hg : ∀ i, g (σ i) = -g i)
    (h0 : ∀ i, f i = 0 → g i = 0)
    (hb : ∀ i, ‖factor (f i)‖ ≤ exp (g i) + exp (-g i))
    (U : Finset I) (hu : ∀ i ∈ U, σ i ∈ U) (k : ℕ) : ‖Z U k f‖ ≤ Tilt.Z U k g := by
  induction U using Finset.strongInductionOn generalizing k with
  | _ U ih =>
    by_cases he : ∀ i ∈ U, f i = 0
    · have ha (A : Finset I) (hA : A ∈ powersetCard k U) : ∑ i ∈ A, f i = 0 :=
        sum_eq_zero fun i hi => he i ((mem_powersetCard.mp hA).1 hi)
      have hz : Z U k f = (U.card.choose k:ℂ) := by
        rw [Z]
        refine (sum_congr (s₁:=powersetCard k U) rfl
          (fun A hA => show Complex.exp (∑ i ∈ A, f i) = 1 by rw [ha A hA,Complex.exp_zero])).trans ?_
        simp
      rw [hz,Tilt.vanish U k (g:=fun _ => 0) (fun i hi => h0 i (he i hi))]
      simp [Tilt.Z,mass,Tilt.wt]
    push_neg at he
    obtain ⟨i,hi,hn⟩ := he
    have hij : i ≠ σ i := by
      intro he
      have ht := hf i
      rw [← he] at ht
      exact hn (by linear_combination (norm:=ring) (1/2:ℂ)*ht)
    let V := (U.erase i).erase (σ i)
    have hm : σ i ∈ U.erase i := mem_erase.mpr ⟨hij.symm,hu i hi⟩
    have hw : insert i (insert (σ i) V) = U := by
      unfold V
      rw [insert_erase hm,insert_erase hi]
    have hv (j : I) (hj : j ∈ V) : σ j ∈ V := by
      obtain ⟨h1,h2⟩ := mem_erase.mp hj
      obtain ⟨h3,h4⟩ := mem_erase.mp h2
      exact mem_erase.mpr ⟨hs.injective.ne h3,mem_erase.mpr
        ⟨fun e => h1 ((hs.eq_iff).mp e),hu j h4⟩⟩
    have hh (p : ℕ) := ih V (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi)) hv p
    have h1 : i ∉ V := by simp [V]
    have h2 : σ i ∉ V := by simp [V]
    rw [← hw]
    match k with
    | 0 => simp [zero,Potential.zero]
    | 1 =>
      rw [level_one V h1 h2 hij (hf i),Tilt.add _ (by simp [h1,hij] : i ∉ insert (σ i) V) 0,
        Tilt.add _ h2,Potential.zero,Potential.zero,hg i]
      exact (norm_add_le _ _).trans ((add_le_add (hh 1) (hb i)).trans_eq (by ring))
    | k+2 =>
      rw [insert_two V h1 h2 hij k (hf i),insert_real V h1 h2 hij k (hg i)]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      exact add_le_add ((norm_add_le _ _).trans (add_le_add (hh _) (hh _)))
        (mul_le_mul (hb i) (hh _) (norm_nonneg _) (by positivity))

end Phase

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Phase.compare
