import ImpactDiffuseFrontSweepPoint

/-! Sharp number of volume scans for distinct incident Mach numbers, even with additional point
germs. In every open interval of strengths there is a shock left uncalibrated. -/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

variable (D : Regime) (Q : Sweep) {n : ℕ} (E : Fin n → Regime)

def completeBand (D : Regime) (Q : Sweep) (a b : ℝ) :=
  ∀ G, common D Q G → Calorimetry.shock (experiment D) G (sensor D a b).φ = D.heating*(b-a)

theorem scan_bound (a b : Fin n → ℝ) (ha : ∀ i, a i < b i)
    (hs : ∀ i, (E i).toMedium = D.toMedium)
    (hi : Function.Injective (fun i => (E i).mach))
    (hc : ∀ i, completeBand (E i) Q (a i) (b i)) : n ≤ (slices Q (energy D)).length := by
  have ht (i : Fin n) : (E i).r⁻¹ ∈ slices Q (energy D) := by
    rw [← (fixed_material (E i) D (hs i)).2]
    exact (band_iff (E i) Q _ _ (ha i)).mp (hc i)
  choose f hf using fun i => List.mem_iff_get.mp (ht i)
  have h : Function.Injective f := by
    intro i j he
    apply hi
    apply (same_slice (E i) (E j)).mp
    rw [← hf,← hf,he]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f h

def directScan : List ℝ → Sweep
  | [] => .stop
  | τ::L => .scan τ (fun _ => directScan L)

theorem scanned (L : List ℝ) (F : Plane → ℝ) : slices (directScan L) F = L := by
  induction L with
  | nil => rfl
  | cons τ L ih => rw [directScan,slices,ih]

theorem sufficient_scans :
    ∃ Q, (slices Q (energy D)).length = n ∧ ∀ i a b, a < b → completeBand (E i) Q a b := by
  let L := List.ofFn fun i => (E i).r⁻¹
  refine ⟨directScan L,by rw [scanned,List.length_ofFn],fun i a b h => ?_⟩
  apply (band_iff (E i) _ _ _ h).mpr
  rw [scanned]
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem unscanned_in (w : Medium) (l r L : ℝ) (hl : 1 ≤ l) (hr : l < r) (hL : 0 ≤ L) :
    ∃ E : Regime, E.toMedium = w ∧ E.mach ∈ Ioo l r ∧ laboratory E = L ∧
      E.r⁻¹ ∉ slices Q (energy E) := by
  let f (x : ℝ) := ((3*x-1)/2)⁻¹
  have hf : Function.Injective f := by
    intro x y h
    simp only [f,inv_inj] at h
    linarith only [h]
  let D₀ := setup w 2 L (by norm_num)
  obtain ⟨M,hM,hn⟩ := (Ioo_infinite hr).exists_not_mem_finite
    ((slices Q (energy D₀)).finite_toSet.preimage hf.injOn)
  have hm := hl.trans_lt hM.1
  exact ⟨setup w M L hm,rfl,hM,(calibration w M L hm hL).2,hn⟩

theorem uncalibrated_in (w : Medium) (l r L : ℝ) (hl : 1 ≤ l) (hr : l < r) (hL : 0 ≤ L) :
    ∃ E : Regime, E.toMedium = w ∧ E.mach ∈ Ioo l r ∧ laboratory E = L ∧
      ∀ a b : ℝ, a < b → ¬ completeBand E Q a b := by
  obtain ⟨B,hm,ht,hb,hn⟩ := unscanned_in Q w l r L hl hr hL
  exact ⟨B,hm,ht,hb,fun a b h hs => hn ((band_iff B Q a b h).mp hs)⟩

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.scan_bound
#print axioms Kasumi.Impact.Atlas.DiffuseFront.scanned
#print axioms Kasumi.Impact.Atlas.DiffuseFront.sufficient_scans
#print axioms Kasumi.Impact.Atlas.DiffuseFront.unscanned_in
#print axioms Kasumi.Impact.Atlas.DiffuseFront.uncalibrated_in
