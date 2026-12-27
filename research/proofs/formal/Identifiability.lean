import PhaseDrag

/-!
Classification for complete pairwise drag with equal deposition on each edge.
The quantifier is universal over admissible resistance matrices. Thus a
failure provides two distinct laws producing the same phase forces at
the event. No trajectory or constitutive law is assumed known.
-/
noncomputable section
namespace Kasumi.Identifiability
open PhaseAffine PhaseDrag Finset

variable {I A : Type*} [Fintype I] [Fintype A]
def Identified (v : I → A → ℝ) (b : I → ℝ) :=
  ∀ k l, Law k → Law l → force v k = force v l → rate v b k = rate v b l
def Spatial (v : I → A → ℝ) :=
  ∀ k l, Law k → Law l → force v k = force v l → heat v k = heat v l

/-- Common sphere in velocity space, including zero radius. -/
def Cospherical (v : I → A → ℝ) :=
  ∃ c : A → ℝ, ∃ r2 : ℝ, 0 ≤ r2 ∧ ∀ i, ∑ a, (v i a-c a)^2 = r2

omit [Fintype I] in
theorem sphere (v : I → A → ℝ) : Cospherical v ↔ affine v (sq v) := by
  constructor
  · rintro ⟨c,r,_,hr⟩
    refine ⟨r - ∑ a, c a^2,fun a => 2*c a,fun i => ?_⟩
    rw [←hr i]
    unfold PhaseDrag.sq dot
    rw [←sum_sub_distrib,←sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    ring
  rintro ⟨d,w,h⟩
  by_cases hI : Nonempty I
  · have he (i : I) : (∑ a, (v i a-w a/2)^2) = d + ∑ a, (w a/2)^2 := by
      rw [eq_sub_of_add_eq (h i).symm]
      unfold PhaseDrag.sq dot
      rw [←sum_sub_distrib,←sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      ring
    obtain ⟨i⟩ := hI
    exact ⟨fun a => w a/2,_,(he i) ▸ (sum_nonneg fun _ _ => sq_nonneg _),he⟩
  exact ⟨fun _ => 0,0,le_rfl,fun i => (hI ⟨i⟩).elim⟩

def base (c : I → ℝ) (i j : I) := 1+|c i*c j|
def perturbed (c : I → ℝ) (i j : I) := base c i j+c i*c j

omit [Fintype I] in
theorem both (c : I → ℝ) : Law (base c) ∧ Law (perturbed c) ∧
    ∀ i j, 0 < base c i j ∧ 0 < perturbed c i j := by
  have h (i j : I) : 0 < base c i j ∧ 0 < perturbed c i j := by
    unfold perturbed base
    constructor
    · exact add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
    linarith only [neg_le_abs (c i*c j)]
  have hs (i j : I) : base c i j = base c j i := by unfold base; rw [mul_comm]
  exact ⟨⟨hs,fun i j => (h i j).1.le⟩,
    ⟨fun i j => by rw [perturbed,perturbed,hs i j,mul_comm (c i)],fun i j => (h i j).2.le⟩,h⟩

theorem change {c : I → ℝ} (hc : ∑ i, c i = 0) (x : I → ℝ) (i : I) :
    lap (perturbed c) x i = lap (base c) x i - c i * dot c x := by
  unfold lap perturbed dot
  simp only [add_mul,sum_add_distrib]
  have hi : (∑ j, c i*c j*(x i-x j)) =
      (c i*x i)*(∑ j, c j) - c i*(∑ j, c j*x j) := by
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [hi,hc]
  ring

variable (v : I → A → ℝ) (b : I → ℝ)
theorem invisible {c : I → ℝ} (hc : balanced v c) :
    force v (perturbed c) = force v (base c) ∧
    rate v b (perturbed c) - rate v b (base c) = dot c b * dot c (sq v) / 2 := by
  have hf : force v (perturbed c) = force v (base c) := by
    funext i a
    rw [force,change hc.1,hc.2 a,mul_zero,sub_zero]
    rfl
  refine ⟨hf,?_⟩
  rw [energy_form,energy_form,hf]
  have hl : dot b (lap (perturbed c) (sq v)) =
      dot b (lap (base c) (sq v)) - dot c b * dot c (sq v) := by
    unfold dot
    rw [sum_mul,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [change hc.1]
    unfold dot
    ring
  rw [hl]
  ring

theorem counterexample (hb : ¬ affine v b) (hv : ¬ Cospherical v) :
    ∃ k l, Law k ∧ Law l ∧ (∀ i j, 0 < k i j ∧ 0 < l i j) ∧
      force v k = force v l ∧ (∑ i, heat v k i) = (∑ i, heat v l i) ∧
      rate v b k ≠ rate v b l := by
  obtain ⟨c,hc,h1,h2⟩ := common hb (mt (sphere v).mpr hv)
  obtain ⟨hk,hl,hp⟩ := both c
  obtain ⟨hf,hr⟩ := invisible v b hc
  refine ⟨base c,perturbed c,hk,hl,hp,hf.symm,equal_total v hk.1 hl.1 hf.symm,?_⟩
  intro he
  exact (div_ne_zero (mul_ne_zero h1 h2) (by norm_num : (2:ℝ) ≠ 0))
    (hr.symm.trans (sub_eq_zero.mpr he.symm))

/-- The geometry of the observed velocities and the *inverse*
temperatures decide whether total drag entropy can be inferred. -/
theorem criterion : Identified v b ↔ Cospherical v ∨ affine v b := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨k,l,hk,hl,_,hf,_,ne⟩ := counterexample v b hn.2 hn.1
    exact ne (h k l hk hl hf)
  intro h k l hk hl hf
  exact sufficient v b (Or.symm ((or_congr_left (sphere v)).mp h)) hk.1 hl.1 hf

/-- To infer every phase's heat separately, a common sphere is
necessary and sufficient regardless of how temperatures are observed. -/
theorem phasewise : Spatial v ↔ Cospherical v := by
  constructor
  · intro h
    have hid : Identified v (sq v) := by
      intro k l hk hl hf
      rw [rate,rate,h k l hk hl hf]
    exact ((criterion v _).mp hid).elim id (sphere v).mpr
  intro hs k l _ _ hf
  funext i
  rw [local_power,local_power,hf,affine_lap v ((sphere v).mp hs) hf]

end Kasumi.Identifiability
#print axioms Kasumi.Identifiability.sphere
#print axioms Kasumi.Identifiability.both
#print axioms Kasumi.Identifiability.change
#print axioms Kasumi.Identifiability.invisible
#print axioms Kasumi.Identifiability.counterexample
#print axioms Kasumi.Identifiability.criterion
#print axioms Kasumi.Identifiability.phasewise
