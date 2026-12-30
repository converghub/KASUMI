import ImpactDiffuseFrontShearSurvey

/-!
Exact adaptive costs at fixed regime. Wave choice cannot reduce the number of windows needed
for separated band totals. Finitely many uninspected mixed points still permit independent
small changes of both physical allocations under the same common law.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront.Shear
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)

open Calorimetry

variable {D : Regime} (T : Survey D) {n : ℕ} (a b : Fin n → ℝ)

theorem lower_bound (hw : ∀ i, a i < b i)
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hs : ∀ i, Determines D (answers T) (a i) (b i)) :
    n ≤ (launches T).length := by
  rw [←launch_count]
  exact DiffuseFront.lower_bound (compile T) a b hw hd
    (fun i => (band_criterion _ _ (response T)).mp (hs i))

theorem upper_bound (D : Regime) (P : Waves) :
    ∃ Q : Survey D, (launches Q).length = n ∧
      (∀ U ∈ launches Q, U = P) ∧ ∀ i, Determines D (answers Q) (a i) (b i) := by
  have hi (R : Protocol (experiment D P)) : ∀ U ∈ launches (repeatWave P R), U = P := by
    induction R with
    | stop => simp [repeatWave,launches]
    | inspect p k ih => rw [repeatWave,launches]; exact ih _
    | measure s k ih =>
      rw [repeatWave,launches]
      intro U h
      exact (List.mem_cons.mp h).elim id (ih _ U)
  obtain ⟨R,hn,hs⟩ := DiffuseFront.upper_bound a b D
  let Q := repeatWave P (direct P R)
  have he : compile Q = R := (repeat_reduction _ _).trans (reduce_direct _ _)
  refine ⟨Q,by rw [←launch_count,he,hn],hi _,fun i => ?_⟩
  rw [band_criterion _ _ (response Q),he]
  exact hs i

theorem missed (hw : ∀ i, a i < b i)
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hk : (launches T).length < n) :
    ∃ i, Ambiguous D (answers T) univ (a i) (b i) := by
  obtain ⟨i,h⟩ := DiffuseFront.finite_survey (compile T) a b hw hd
    ((launch_count T).trans_lt hk)
  exact ⟨i,from_base (response T) h⟩

theorem independent_heat (Y : Fin n → ℝ) (hi : Function.Injective Y)
    {V : Set Plane} (hv : IsOpen V) (hm : ∀ i, hiddenState D (Y i) ∈ V)
    (hp : ∀ i, hiddenState D (Y i) ∉ inspections T) :
    ∀ᶠ u : Fin n → ℝ in 𝓝 0, ∃ G,
      Common D.toMedium G ∧ answers T G = answers T (energy D) ∧
      (∀ p ∉ V, G =ᶠ[𝓝 p] energy D) ∧
      ∀ i, frontHeat D G (Y i) = D.heating + u i ∧
        frontWork D G (Y i) = D.work - u i := by
  rw [←inspection_list] at hp
  filter_upwards [DiffuseFront.independent_heat (compile T) Y hi hv hm hp] with u hu
  obtain ⟨G,hg,hl,hr,hv⟩ := hu
  exact ⟨G,common D G hg.accounts.1.1,(response T _).trans (hl.1.trans (response T _).symm),
    hr,hv⟩

end Kasumi.Impact.Atlas.DiffuseFront.Shear
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.lower_bound
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.upper_bound
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.missed
#print axioms Kasumi.Impact.Atlas.DiffuseFront.Shear.independent_heat
