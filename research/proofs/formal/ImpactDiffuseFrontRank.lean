import ImpactDiffuseFrontLocalization

/-!
An adaptive transcript with any finite number of local constitutive inspections needs at least
N scalar windows to identify N separate band totals.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Calorimetry

variable {D : Regime} (P : Protocol (experiment D)) {n : ℕ} (a b : Fin n → ℝ)

theorem patch_bound {V : Set Plane} (hv : IsOpen V) (hu : ∀ j, arc D (a j) (b j) ⊆ V)
    (hw : ∀ j, a j < b j)
    (hd : Pairwise (fun j k => Disjoint (Icc (a j) (b j)) (Icc (a k) (b k))))
    (hs : ∀ j, accessible P (differential D (a j) (b j)) V) :
    n ≤ (windows P).length := by
  choose c hc using fun j => on_patch P _ hv (hs j)
  let M : Matrix (Index P) (Fin n) ℝ :=
    fun i k => response ((windows P).get i) (arc D (a k) (b k))
  let C : Matrix (Fin n) (Index P) ℝ := fun j i => (D.m*(b j-a j))⁻¹ * c j i
  have hm : C * M = 1 := by
    ext j k
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [C,M,mul_assoc,←Finset.mul_sum,← hc j _ (compact_arc D (a k) (b k)).measurableSet (hu k)]
    by_cases h : j = k
    · subst k
      rw [if_pos rfl,diagonal D _ _ (hw j),inv_mul_cancel₀ (mul_pos D.m_pos (sub_pos.mpr (hw j))).ne']
    rw [if_neg h,off_diagonal D _ _ _ _ (hd h),mul_zero]
  have hi : Function.Injective M.mulVecLin := by
    intro u v h
    have hv := congrArg (Matrix.mulVec C) h
    simpa only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,hm,Matrix.one_mulVec] using hv
  simpa only [Module.finrank_pi,Index,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hi

theorem lower_bound (hw : ∀ j, a j < b j)
    (hd : Pairwise (fun j k => Disjoint (Icc (a j) (b j)) (Icc (a k) (b k))))
    (hs : ∀ j, solvable P (differential D (a j) (b j))) :
    n ≤ (windows P).length :=
  patch_bound P a b isOpen_univ (fun _ => subset_univ _) hw hd
    (fun j => (unrestricted P _).mpr (hs j))

theorem missed_band (hw : ∀ j, a j < b j)
    (hd : Pairwise (fun j k => Disjoint (Icc (a j) (b j)) (Icc (a k) (b k))))
    (hk : (windows P).length < n) : ∃ j, ¬ solvable P (differential D (a j) (b j)) :=
  not_forall.mp (fun h => (not_le.mpr hk) (lower_bound P a b hw hd h))

theorem inspections (u v : ℝ) (hu : u < v) (hp : windows P = []) :
    ¬ solvable P (differential D u v) := by
  intro h
  obtain ⟨c,hc⟩ := linear_reading P _ h
  have h0 : IsEmpty (Index P) := ⟨fun i => by simpa [hp] using i.isLt⟩
  have he := hc _ (compact_arc D u v).measurableSet
  rw [diagonal D u v hu,Finset.sum_of_isEmpty] at he
  exact (mul_pos D.m_pos (sub_pos.mpr hu)).ne' he

def direct : List (Gauge (experiment D)) → Protocol (experiment D)
  | [] => .stop
  | s::L => .measure s (fun _ => direct L)

theorem direct_windows (L : List (Gauge (experiment D))) : windows (direct L) = L := by
  induction L with
  | nil => rfl
  | cons s L ih => rw [direct,windows,ih]

theorem achieved (L : List (Gauge (experiment D))) (s : Gauge (experiment D)) (h : s ∈ L) :
    solvable (direct L) s := by
  apply (identifiable (direct L) s).mp
  intro G _ he
  exact ((replies_match _ G).mp he).1 s (by rwa [direct_windows])

theorem upper_bound (D : Regime) : ∃ Q : Protocol (experiment D), (windows Q).length = n ∧
    ∀ j, solvable Q (differential D (a j) (b j)) := by
  let L := List.ofFn fun j => differential D (a j) (b j)
  refine ⟨direct L,by rw [direct_windows,List.length_ofFn],fun j => achieved L _ ?_⟩
  exact List.mem_ofFn.mpr ⟨j,rfl⟩

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.patch_bound
#print axioms Kasumi.Impact.Atlas.DiffuseFront.lower_bound
#print axioms Kasumi.Impact.Atlas.DiffuseFront.missed_band
#print axioms Kasumi.Impact.Atlas.DiffuseFront.inspections
#print axioms Kasumi.Impact.Atlas.DiffuseFront.direct_windows
#print axioms Kasumi.Impact.Atlas.DiffuseFront.achieved
#print axioms Kasumi.Impact.Atlas.DiffuseFront.upper_bound
