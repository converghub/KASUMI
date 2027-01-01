import continuum_chamber
import continuum_limit

/-!
A unique three-phase solution does not make unvalidated point sampling
reliable. A smooth reconstruction can agree in a neighbourhood of every
probe, preserve total energy and have an order-one error on almost the
whole chamber. The reconstruction depends on the chosen finite tests.
-/
noncomputable section
namespace Kasumi.Continuum.Chamber
open Coupled General General.Thermal Exchange Validation MeasureTheory Set Filter Topology
open scoped ENNReal

abbrev Probe := Row Unit Empty Axis ⊕ Empty

def site : Probe → X
  | .inl (.body _ x _) => x
  | .inl (.face s _ _) => Empty.elim s
  | .inr s => Empty.elim s

def inside : Set X :=
  Set.univ.pi (fun j : Slot => Set.Ioo (if j = 0 then 0 else -1) (1:ℝ))

theorem inside_spec {x : X} (hx : x ∈ inside) :
    x ∈ box ∧ ¬(x 0 = 0 ∨ lateral x) := by
  have h := Set.mem_univ_pi.mp hx
  have ht : x 0 ∈ Ioo (0:ℝ) 1 := by simpa using h 0
  have hs (j : Axis) : |x j.succ| < 1 := abs_lt.mpr (by simpa using h j.succ)
  refine ⟨⟨ht.1.le,ht.2.le,fun j => (hs j).le⟩,?_⟩
  rintro (he|⟨j,he⟩)
  · exact ht.1.ne' he
  · exact (hs j).ne he

theorem inside_volume : volume inside = 8 := by
  rw [inside,volume_pi_pi,Fin.prod_univ_succ,Fin.prod_univ_three]
  norm_num [Real.volume_Ioo,show (2 : Slot) ≠ 0 from by decide]

theorem box_volume : volume box = 8 := by
  have h : box = Set.univ.pi (fun j : Slot => Set.Icc (if j = 0 then 0 else -1) (1:ℝ)) := by
    ext x
    rw [Set.mem_univ_pi]
    constructor
    · intro hx j
      cases j using Fin.cases
      · simpa using (show x 0 ∈ Icc (0:ℝ) 1 from ⟨hx.1,hx.2.1⟩)
      · next i => simpa using abs_le.mp (hx.2.2 i)
    intro h
    have ht : x 0 ∈ Icc (0:ℝ) 1 := by simpa using h 0
    exact ⟨ht.1,ht.2,fun i => abs_le.mpr (by simpa using h i.succ)⟩
  rw [h,volume_pi_pi,Fin.prod_univ_succ,Fin.prod_univ_three]
  norm_num [Real.volume_Icc,show (2 : Slot) ≠ 0 from by decide]

/-- Keep the data and every sampled germ fixed, while attaining one on
a compact subset with any requested lower bound below the chamber volume. -/
theorem cutoff (S : Finset X) {r : ℝ≥0∞} (hr : r < volume box) :
    ∃ f : Scalar, (∀ n : ℕ, ContDiff ℝ n f) ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ S, f =ᶠ[𝓝 x] 0) ∧ (∀ x : X, x 0 = 0 ∨ lateral x → f x = 0) ∧
      r < volume {x ∈ box | f x = 1} := by
  have ho : IsOpen inside := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hv : volume (inside \ (S : Set X)) = volume box :=
    (measure_diff_null (S.measure_zero volume)).trans (inside_volume.trans box_volume.symm)
  obtain ⟨K,hK,hc,hvK⟩ := (ho.sdiff S.finite_toSet.isClosed).exists_lt_isCompact (hr.trans_eq hv.symm)
  obtain ⟨f,hz,hu,hf⟩ := exists_smooth_zero_one_nhds_of_isClosed (modelWithCornersSelf ℝ X)
    (ho.sdiff S.finite_toSet.isClosed).isClosed_compl hc.isClosed
    (Set.disjoint_right.mpr (fun _ hx h => h (hK hx)))
  refine ⟨f,contDiff_infty.mp (contMDiff_iff_contDiff.mp f.contMDiff),hf,?_,?_,?_⟩
  · exact fun x hx => eventually_nhdsSet_iff_forall.mp hz x fun h => h.2 hx
  · exact fun x hx => hz.self_of_nhdsSet x fun h => (inside_spec h.1).2 hx
  · exact hvK.trans_le (measure_mono fun x hx => ⟨(inside_spec (hK hx).1).1,hu.self_of_nhdsSet x hx⟩)

theorem zero_exchange :
    Prescribed 0 fixedData fixedData (install 0 fixedData) ∧
    ∀ p, Prescribed 0 fixedData fixedData p → EqOn (Exchange.thermal p) fixedData box ∧
      ∀ x ∈ box, ∀ i, values p x i = values (install 0 fixedData) x i := by
  have hb : Exchange.Balanced 0 := by simp [Exchange.Balanced]
  have hr : Exchange.Regular 0 0 := ⟨continuous_const,fun _ _ => LipschitzWith.const 0⟩
  have hd : ExactRate 0 fixedData := by simp [ExactRate,fixedData,dx]
  have hp : Prescribed 0 fixedData fixedData (install 0 fixedData) :=
    ⟨install_chamber hb contDiff_const hd,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  refine ⟨hp,fun p h => ⟨?_,fun _ hx => chamber_unique hr h hp hx⟩⟩
  obtain ⟨y,hy⟩ := trajectories hr fixedData
  exact (attained hr hy h).trans (attained hr hy hp).symm

def redistribute (f : Scalar) : Profile := fun x i => datum i + share i * f x

theorem redistribute_total (f : Scalar) (x : X) : ∑ i, redistribute f x i = 9 := by
  rw [Fin.sum_univ_three]
  change 1 + 1 * f x + (4 + (-1 / 2) * f x) + (4 + (-1 / 2) * f x) = 9
  ring

/-- Even the aggregate fluxes on all of space-time and all the heat
readings with common readouts fail to distinguish this reconstruction. -/
theorem common_observations (f : Scalar) :
    (install 0 (redistribute f)).snapshot = (install 0 fixedData).snapshot ∧
    ∀ φ d, (install 0 (redistribute f)).eight φ d = (install 0 fixedData).eight φ d := by
  let u := redistribute f
  have ht : (install 0 u).sumCurrent Bulk.Field.thermal =
      (install 0 fixedData).sumCurrent Bulk.Field.thermal := by
    funext c k x
    cases k using Fin.cases
    · change (∑ i, (material u i).thermal 0 x) = ∑ i, (material fixedData i).thermal 0 x
      simp only [Bulk.Field.thermal, Bulk.Field.mass, material, liftField, Fin.cases_zero,
        mul_one,one_mul,add_zero]
      rw [redistribute_total]
      rw [Fin.sum_univ_three]
      change (9:ℝ) = 1 + 4 + 4
      norm_num
    · simp [Flow.sumCurrent,install,material,Bulk.Field.thermal,Bulk.Field.mass,liftField]
  have he : (install 0 u).sumCurrent Bulk.Field.total =
      (install 0 fixedData).sumCurrent Bulk.Field.total := by
    funext c k x
    change (∑ i, (material u i).total k x) = ∑ i, (material fixedData i).total k x
    simp only [material_total]
    exact congrFun (congrFun (congrFun ht c) k) x
  refine ⟨Prod.ext rfl (Prod.ext rfl (Prod.ext he (Prod.ext ht rfl))),fun φ d => ?_⟩
  have hs : (install 0 u).shock = (install 0 fixedData).shock := funext fun s => Empty.elim s
  have hl : (install 0 u).slip = (install 0 fixedData).slip := funext fun s => Empty.elim s
  change (install 0 u).eight φ d = _
  rw [Flow.eight,Flow.eight,hs,hl,Flow.growth,Flow.growth,Flow.term,Flow.term,ht]
  rfl

theorem local_exact {u : Profile} {x : X} (hc : ContDiff ℝ 1 u)
    (h : u =ᶠ[𝓝 x] fixedData) :
    (∀ i, values (install 0 u) x i = values (install 0 fixedData) x i) ∧
      ∀ r, (problem 0 id).residual u (.inl (.body () x r)) = 0 := by
  refine ⟨fun i => ?_,fun r => ?_⟩
  · simp only [values,install,material,h.eq_of_nhds,Pi.zero_apply]
  change rows ((problem 0 id).field u) ((problem 0 id).sites u) (.body () x r) = 0
  by_cases hx : x ∈ box
  · rw [rows_body _ (show x ∈ ((problem 0 id).sites u).bulk () from hx),
      bulk_formula 0 id (x := u) hc]
    cases r with
    | energy i =>
      have hh : (fun z => u z i) =ᶠ[𝓝 x] fun _ => datum i :=
        h.mono fun _ he => congrFun he i
      simp only [derivative,dx,id_eq,hh.fderiv_eq (𝕜 := ℝ),fderiv_const_apply,
        ContinuousLinearMap.zero_apply,Pi.zero_apply,sub_zero]
    | exchange => simp
    | _ => rfl
  exact rows_body_off _ (show x ∉ ((problem 0 id).sites u).bulk () from hx) _

structure Sampled (q : TestSet Probe) (u : Profile) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n u
  trace : Trace u
  positive : ∀ x i, 0 < u x i
  conservative : ∀ x, ∑ i, u x i = 9
  same : (install 0 u).snapshot = (install 0 fixedData).snapshot
  heat : ∀ φ d, (install 0 u).eight φ d = (install 0 fixedData).eight φ d
  local_data : ∀ j ∈ q.rows, u =ᶠ[𝓝 (site j)] fixedData
  values_at : ∀ j ∈ q.rows, ∀ i,
    values (install 0 u) (site j) i = values (install 0 fixedData) (site j) i
  rows_at : ∀ j ∈ q.rows, ∀ r,
    (problem 0 id).residual u (.inl (.body () (site j) r)) = 0

namespace Sampled

theorem zero {q : TestSet Probe} {u : Profile} (h : Sampled q u) :
    ∀ j ∈ q.rows, (problem 0 id).residual u j = 0 := by
  rintro ((⟨⟨⟩,x,r⟩|⟨s,_,_⟩)|s) hj
  · exact h.rows_at _ hj r
  · exact Empty.elim s
  · exact Empty.elim s

theorem accepted {q : TestSet Probe} {u : Profile} (h : Sampled q u) :
    u ∈ TestSet.keep (problem 0 id).residual q := by
  intro j hj
  rw [h.zero j hj,abs_zero]
  exact q.pos.le

end Sampled

/-- With the fixed zero law the actual thermal state is unique. At any
finite test resolution, however, the smooth candidate's gas error can
equal one on any requested fraction strictly below the full volume. -/
theorem sampling_gap (q : TestSet Probe) {r : ℝ≥0∞} (hr : r < volume box) :
    ∃ u, Sampled q u ∧ r < volume {x ∈ box | u x 0 - fixedData x 0 = 1} := by
  classical
  obtain ⟨f,hf,hs,hz,ht,hv⟩ := cutoff (q.rows.image site) hr
  have hc (n : ℕ) : ContDiff ℝ n (redistribute f) :=
    contDiff_pi.mpr fun i => contDiff_const.add (contDiff_const.mul (hf n))
  have he (x : X) (hx : f x = 0) : redistribute f x = datum := by
    funext i
    simp [redistribute,hx]
  have hm (j) (hj : j ∈ q.rows) : redistribute f =ᶠ[𝓝 (site j)] fixedData :=
    (hz _ (Finset.mem_image_of_mem site hj)).mono fun y hy => he y hy
  have ha : ContDiff ℝ 1 (redistribute f) := by simpa using hc 1
  obtain ⟨h₁,h₂⟩ := common_observations f
  refine ⟨redistribute f,⟨hc,fun x _ hx => he x (ht x hx),?_,redistribute_total f,h₁,h₂,hm,
    fun j hj => (local_exact ha (hm j hj)).1, fun j hj => (local_exact ha (hm j hj)).2⟩,?_⟩
  · intro x i
    obtain ⟨hl,hu⟩ := hs x
    fin_cases i <;> norm_num [redistribute,datum,share] <;> linarith
  · apply hv.trans_le
    apply measure_mono
    rintro x ⟨hx,h⟩
    refine ⟨hx,?_⟩
    simp [redistribute,fixedData,share,h]

theorem failure (q : TestSet Probe) :
    ∃ u, Sampled q u ∧ u ∈ TestSet.keep (problem 0 id).residual q ∧
      ¬ (problem 0 id).Exact u ∧
      (∃ x ∈ box, u x 0 - fixedData x 0 = 1) ∧
      0 < volume {x ∈ box | 1/2 < u x 0 - fixedData x 0} := by
  obtain ⟨u,h,hv⟩ := sampling_gap q (r := 0) (by rw [box_volume]; norm_num)
  obtain ⟨x,hx,he⟩ := nonempty_of_measure_ne_zero hv.ne'
  refine ⟨u,h,h.accepted,?_,⟨x,hx,he⟩,?_⟩
  · intro hex
    have h₀ : u x = fixedData x :=
      (zero_exchange.2 _ (prescribed 0 id h.trace hex)).1 hx
    rw [h₀,sub_self] at he
    exact zero_ne_one he
  · exact hv.trans_le (measure_mono fun _ hz =>
      ⟨hz.1,(by norm_num : (1:ℝ)/2 < 1).trans_eq hz.2.symm⟩)

end Kasumi.Continuum.Chamber
end

#print axioms Kasumi.Continuum.Chamber.inside_spec
#print axioms Kasumi.Continuum.Chamber.inside_volume
#print axioms Kasumi.Continuum.Chamber.box_volume
#print axioms Kasumi.Continuum.Chamber.cutoff
#print axioms Kasumi.Continuum.Chamber.zero_exchange
#print axioms Kasumi.Continuum.Chamber.redistribute_total
#print axioms Kasumi.Continuum.Chamber.common_observations
#print axioms Kasumi.Continuum.Chamber.local_exact
#print axioms Kasumi.Continuum.Chamber.Sampled.zero
#print axioms Kasumi.Continuum.Chamber.Sampled.accepted
#print axioms Kasumi.Continuum.Chamber.sampling_gap
#print axioms Kasumi.Continuum.Chamber.failure
