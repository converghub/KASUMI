import EvolveMinimax
import Mathlib.Order.Interval.Set.Infinite

/-! Even complete time histories on finitely many parallel sensor planes
leave the uniform worst-case radius unchanged. Requiring a continuous
fit through one central reading can double this radius. -/
noncomputable section
namespace Kasumi.Evolve
open Set Coupled General General.Thermal

variable {S : Set X} {F : Set ℝ}

def sampleAt (s : ℝ) : X := ![1,s,0,0]

theorem sample_box {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : sampleAt s ∈ box := by
  refine ⟨zero_le_one, le_rfl, ?_⟩
  intro j
  fin_cases j <;> simp [sampleAt, abs_of_pos hs.1, hs.2.le]

theorem sample_limit : Continuous sampleAt := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [sampleAt,continuous_id',continuous_const]

theorem sample_origin : sampleAt 0 = Thermal.center 1 := by
  funext i
  fin_cases i <;> simp [sampleAt,Thermal.center,Pi.single_apply]

theorem outside_dense (hf : F.Finite) : (0:ℝ) ∈ closure (Ioo 0 1 \ F) := by
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨s,hs,hn⟩ := (Ioo_infinite (lt_min zero_lt_one he)).exists_not_mem_finite hf
  exact ⟨s,⟨⟨hs.1,(lt_min_iff.mp hs.2).1⟩,hn⟩,
    by simpa [Real.dist_eq,abs_of_pos hs.1] using (lt_min_iff.mp hs.2).2⟩

/-- The central branch has exactly the same observed trace as a branch
that remains dormant at any selected point off the sensor planes. -/
theorem cut_out (hS : S ⊆ box) (hf : F.Finite) (hs : ∀ x ∈ S, x 1 ∈ F)
    {s : ℝ} (h : s ∈ Ioo 0 1 \ F) :
    ∃ q : State, Problem q ∧ readGas S q = readGas S (flow true) ∧ gas q (sampleAt s) = 1 := by
  obtain ⟨r,hr,ho⟩ := Metric.isOpen_iff.mp hf.isClosed.isOpen_compl s h.2
  let a := bump (sampleAt s) r
  have ha : Schedule a := by
    refine ⟨⟨bump_c1 _ _, fun z t => ?_⟩, fun _ _ => sq_nonneg _⟩
    simp [a,bump,line]
  refine ⟨lift (deposit a),scheduled ha,?_,?_⟩
  · apply readings_iff.mpr
    intro z hz
    have he : a z = 0 := by
      by_contra hn
      have ht := (dist_le_pi_dist _ _ (1:Slot)).trans_lt (bump_support hr hn 0)
      exact ho (Metric.mem_ball.mpr (show dist (z 1) s < r from ht)) (hs z hz)
    have ht := (hS hz).1
    simp [gas,flow,lift,liftField,deposit,he,shift,amplitude,start,max_eq_left ht,mul_comm]
  · simp [gas,lift,liftField,deposit,a,bump_here,start,base,show sampleAt s 0 = 1 from rfl]

theorem finite_radius (hS : S ⊆ box) (hf : F.Finite) (hs : ∀ x ∈ S, x 1 ∈ F) {r : ℝ} :
    (∃ f : (S → ℝ) → Axis → Scalar, ∀ p, Problem p → ∀ i, ∀ x ∈ box,
      |f (readGas S p) i x - (p.field () i).e x| ≤ r) ↔ 1/2 ≤ r := by
  constructor
  · rintro ⟨f,hf'⟩
    have ht : closure (Ioo 0 1 \ F) ⊆ {s : ℝ | 1 - s^2 ≤ 2*r} := by
      refine closure_minimal ?_ (isClosed_le (continuous_const.sub (continuous_id.pow 2))
        continuous_const)
      intro s h
      obtain ⟨q,hq,he,hv⟩ := cut_out hS hf hs h
      have hl := (abs_le.mp (hf' _ (problem true) 0 _ (sample_box h.1))).1
      have hu := (abs_le.mp (hf' q hq 0 _ (sample_box h.1))).2
      rw [he] at hu
      have e : gas (flow true) (sampleAt s) = 1 + (1-s^2) := by
        simp [gas,flow,lift,liftField,shift,base,direction,amplitude,sampleAt,beta]
      unfold gas at hv e
      change 1 - s^2 ≤ _
      linarith only [hl,hu,hv,e]
    have h0 : 1 - (0:ℝ)^2 ≤ 2*r := ht (outside_dense hf)
    linarith
  · intro hr
    apply (minimax hS (r := fun _ => r) (fun _ _ => by linarith)).mpr
    intro x hx s h _
    have hl := pow_le_pow_left₀ (sub_nonneg.mpr h.2)
      ((sub_le_self _ h.1).trans hx.2.1) 2
    exact (mul_le_of_le_one_left (sq_nonneg _) (beta_bounds hx).2).trans
      (hl.trans (by linarith))

theorem continuous_fit (hS : S ⊆ box) (hf : F.Finite) (hs : ∀ x ∈ S, x 1 ∈ F)
    (hm : Thermal.center 1 ∈ S) (f : (S → ℝ) → Scalar)
    (hc : ∀ p, Problem p → Continuous (f (readGas S p)))
    (fit : ∀ p, Problem p → EqOn (f (readGas S p)) (gas p) S)
    {r : ℝ} (bound : ∀ p, Problem p → ∀ x ∈ box,
      |f (readGas S p) x - gas p x| ≤ r) : 1 ≤ r := by
  let g := f (readGas S (flow true))
  have ht : closure (Ioo 0 1 \ F) ⊆ {s | |g (sampleAt s) - 1| ≤ r} := by
    refine closure_minimal ?_ (isClosed_le
      (((hc _ (problem true)).comp sample_limit).sub continuous_const).abs continuous_const)
    intro s h
    obtain ⟨q,hq,he,hv⟩ := cut_out hS hf hs h
    have hu := bound q hq _ (sample_box h.1)
    rwa [he,hv] at hu
  have h0 : |g (sampleAt 0) - 1| ≤ r := ht (outside_dense hf)
  unfold g at h0
  rw [sample_origin,fit _ (problem true) hm] at h0
  simpa [gas,flow,lift,liftField,shift,base,direction,amplitude,beta_center,Thermal.center,
    beta,Pi.single_apply] using h0

/-- Any consistent branch selector attains the unit guarantee. Choice
is used only on realizable records. -/
theorem select_branch (S : Set X) :
    ∃ f : (S → ℝ) → State, ∀ p, Problem p →
      Problem (f (readGas S p)) ∧ agree S (f (readGas S p)) p ∧
      ∀ i, ∀ x ∈ box, |((f (readGas S p)).field () i).e x - (p.field () i).e x| ≤ 1 := by
  classical
  have aux (y : S → ℝ) : ∃ q, (∃ v, Problem v ∧ readGas S v = y) →
      Problem q ∧ readGas S q = y := by
    by_cases he : ∃ v, Problem v ∧ readGas S v = y
    · obtain ⟨v,hv⟩ := he
      exact ⟨v,fun _ => hv⟩
    exact ⟨flow true,fun h => (he h).elim⟩
  choose f hf using aux
  refine ⟨f,fun p hp => ?_⟩
  obtain ⟨hq,he⟩ := hf _ ⟨p,hp,rfl⟩
  refine ⟨hq,readings_iff.mp he,fun i x hx => ?_⟩
  have h : beta x * (x 0)^2 ≤ 1 := by
    simpa [shift,amplitude,mul_comm] using (shift_bounds true hx).2
  have hu := range_gas hp hx
  have hv := range_gas hq hx
  rw [energy_form _ hq x hx,energy_form _ hp x hx]
  change |base i + direction i * (gas (f (readGas S p)) x - 1) -
    (base i + direction i * (gas p x - 1))| ≤ 1
  fin_cases i <;> simp [direction,abs_le] <;>
    constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2,h]

end Kasumi.Evolve
#print axioms Kasumi.Evolve.sample_box
#print axioms Kasumi.Evolve.sample_limit
#print axioms Kasumi.Evolve.sample_origin
#print axioms Kasumi.Evolve.outside_dense
#print axioms Kasumi.Evolve.cut_out
#print axioms Kasumi.Evolve.finite_radius
#print axioms Kasumi.Evolve.continuous_fit
#print axioms Kasumi.Evolve.select_branch
