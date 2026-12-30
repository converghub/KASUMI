import ImpactLensExactLocal

/-! For uniform bounds the exact minimax loss on a fixed device equals the maximum of its largest unweighted inverse row and the solver-scaled drag row. This formula holds on either side of the global threshold. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)

variable {t : Template} (h : legal t)
variable {r : Rig} (f : Profile) {c : Arc} (v : Vec)
variable {p T a b ε : ℝ} (hp : 0 < p) {N : ℕ} {w : ℕ → ℝ}

theorem physical_margin (t : Template) (p T : ℝ) (N : ℕ) (s ε : ℝ) (j : Fin 5) :
    margin t p T N s (fun _ => ε) (j.castLE (by decide)) =
      massCost (embed (geometry t)) p j/p*ε := by
  rw [margin,flat]
  have he : source (j.castLE (by decide)) = j := by fin_cases j <;> rfl
  have hh : weight T N s (j.castLE (by decide)) = 1 := by fin_cases j <;> rfl
  rw [he,hh,abs_one,one_mul]

theorem drag_margin (hp : 0 < p) (t : Template) (T : ℝ) (N : ℕ) (s : ℝ)
    (he : 0 ≤ ε) (R : ℝ) (hl : ∀ i, margin t p T N s (fun _ => ε) i ≤ R) :
    penalty T N s * charged t p * ε ≤ R := by
  have hz : 0 ≤ charged t p * ε :=
    mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hp.le) he
  have h' (i) (hi : source i = 1) : |weight T N s i| * (charged t p * ε) ≤ R := by
    have hj := hl i
    rwa [margin,flat,hi,nonshock _ (by decide : (1:Fin 5) ≠ 0)] at hj
  rw [mul_assoc,penalty,max_mul_of_nonneg _ _ hz,max_mul_of_nonneg _ _ hz,max_le_iff,max_le_iff]
  exact ⟨by simpa [weight] using h' 1 rfl,h' 6 rfl,h' 7 rfl⟩

theorem flat_le (h : legal t) (hp : 0 < p) (T : ℝ) (N : ℕ) (s : ℝ)
    (he : 0 ≤ ε) (R : ℝ) :
    margin t p T N s (fun _ => ε) ≤ (fun _ => R) ↔ price t p (penalty T N s)*ε ≤ R := by
  constructor
  · intro hu
    rw [price,max_mul_of_nonneg _ _ he,max_le_iff]
    refine ⟨?_,drag_margin hp t T N s he R hu⟩
    obtain ⟨j,hj⟩ := maximum_cost (embed (geometry t)) hp
    have hk := hu (j.castLE (by decide))
    rw [physical_margin,hj] at hk
    rw [←design_cost h,amplification,shape_modes]
    exact hk
  intro hR i
  have hd : (0:Channels) ≤ fun _ => ε := fun _ => he
  obtain ⟨e,hj,hh⟩ := margin_exact hp t T N s hd i
  have hx (j) : |e j-(0:Channels) j| ≤ ε := by simpa using (hj j).le
  have hu : |transfer t p T N s e i-transfer t p T N s 0 i| ≤ R :=
    (transfer_bound h hp s N T hx i).trans hR
  rwa [map_zero,Pi.zero_apply,sub_zero,hh] at hu

theorem sharp_price (hr : InteriorRun r c T) (hb : Band c a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (0:ℝ) δ, ∀ N w, 0 < N → Relax.Admissible 1 w N →
      ∀ R, (∃ F, boxRisk h hp r f c v T a b N w (fun _ => ε) F (fun _ => R)) ↔
        price t p (penalty T N (w N))*ε ≤ R := by
  obtain ⟨δ,hδ,hd⟩ := sharp_box h f v hp hr hb
  refine ⟨δ,hδ,fun u hu n w hn hw R => ?_⟩
  rw [hd n w hn hw (fun _ => u) (fun _ => hu.1) (fun _ => hu.2),flat_le h hp _ _ _ hu.1]

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.physical_margin
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.drag_margin
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.flat_le
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.sharp_price
