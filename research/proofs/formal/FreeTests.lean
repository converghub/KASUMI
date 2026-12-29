import ThermalDual
import FreeStrips

/-! A uniform error claim on arbitrary real observables fails already
on at most m+2 atoms shared by both adversarial laws. Noise is charged
per reading and may vanish on any subset of channels. -/
noncomputable section
namespace Kasumi.Thermal.Free
open PhaseAffine Finset

variable {X J : Type*} [Fintype J] {A : J → X → ℝ} {f : X → ℝ} {ε : J → ℝ} {r : ℝ}

abbrev Budget (J : Type*) [Fintype J] := Fin (Fintype.card J + 2)

def Tests (A : J → X → ℝ) (ε : J → ℝ) (f : X → ℝ) (r : ℝ) :=
  ∀ z : Budget J → X, PairBound (fun j i => A j (z i)) ε (f ∘ z) r

theorem noise_box {a v : ℝ} {b u : J → ℝ} (he : ∀ j, 0 ≤ ε j) :
    |v - (a + dot b u)| + (∑ j, |b j| * ε j) ≤ r ↔
      ∀ y, (∀ j, |y j - u j| ≤ ε j) → |v - (a + dot b y)| ≤ r := by
  constructor
  · intro h y hy
    refine (abs_sub_le v (a + dot b u) (a + dot b y)).trans ?_
    rw [add_sub_add_left_eq_sub,abs_sub_comm (dot b u)]
    refine le_trans (add_le_add le_rfl ?_) h
    unfold dot
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [←mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
  intro h
  let d := fun j => if 0 ≤ b j then ε j else -ε j
  have hd (j) : |d j| = ε j := by simp [d,apply_ite abs,abs_of_nonneg (he j)]
  have hw : dot b d = ∑ j, |b j| * ε j := by
    refine sum_congr rfl fun j _ => ?_
    unfold d
    split
    · simp [abs_of_nonneg ‹0 ≤ b j›]
    · simp [abs_of_neg (lt_of_not_ge ‹¬0 ≤ b j›)]
  have ha := (abs_le.mp (h (fun j => u j + d j) (by simp [hd]))).1
  have hb := (abs_le.mp (h (fun j => u j - d j) (by simp [hd]))).2
  rw [←hw]
  simp only [dot,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at ha hb ⊢
  exact le_sub_iff_add_le.mp (abs_le.mpr ⟨by linarith only [ha], by linarith only [hb]⟩)

abbrev Observation (A : J → X → ℝ) (ε : J → ℝ) :=
  {z : X × (J → ℝ) // ∀ j, |z.2 j - A j z.1| ≤ ε j}

def forecasts (A : J → X → ℝ) (ε : J → ℝ) :
    (ℝ × (J → ℝ)) →ₗ[ℝ] (Observation A ε → ℝ) where
  toFun c z := c.1 + dot c.2 z.val.2
  map_add' c d := by
    ext
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,dot,add_mul,sum_add_distrib]
    ring
  map_smul' c x := by
    ext
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,dot,
      mul_add,mul_sum,mul_assoc]

/-- A single affine estimator on the entire domain, from pair tests in
which only m+2 points need to be considered at once. -/
theorem finite_test (he : ∀ j, 0 ≤ ε j) (hr : 0 ≤ r) :
    Tests A ε f r ↔ Dual A ε f r := by
  classical
  constructor
  · intro h
    rcases isEmpty_or_nonempty X with hX | hX
    · exact ⟨0,0,fun x => isEmptyElim x⟩
    let L := forecasts A ε
    let F := fun z : Observation A ε => f z.val.1
    have hf (s : Finset (Observation A ε))
        (hs : s.card ≤ Module.finrank ℝ (ℝ × (J → ℝ)) + 1) :
        ∃ c, ∀ z ∈ s, |F z - L c z| ≤ r := by
      rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_self] at hs
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=s) (β:=Budget J)
        (by rw [Fintype.card_coe,Fintype.card_fin]; omega)
      let Z := Function.extend e (fun z => z.val.val.1) (fun _ => hX.some)
      obtain ⟨a,b,hb⟩ := (duality _ _ _ _ he hr).mp (h Z)
      refine ⟨(a,b),fun z hz => ?_⟩
      have hh := hb (e ⟨z,hz⟩)
      simp only [Function.comp_apply,Z,e.injective.extend_apply] at hh
      exact (noise_box (u:=fun j => A j z.val.1) (b:=b) he).mp hh z.val.2 z.property
    obtain ⟨⟨a,b⟩,hab⟩ := strips L F hr hf
    exact ⟨a,b,fun x => (noise_box (u:=fun j => A j x) (b:=b) he).mpr
      fun y hy => hab ⟨(x,y),hy⟩⟩
  · rintro ⟨a,b,hb⟩ z
    exact certificate_bound ⟨a,b,fun i => hb (z i)⟩

theorem obstruction (he : ∀ j, 0 ≤ ε j) (hr : 0 ≤ r) (hn : ¬ Dual A ε f r) :
    ∃ (z : Budget J → X) (p q : Budget J → ℝ), Prob p ∧ Prob q ∧
      (∀ j, |dot p (A j ∘ z) - dot q (A j ∘ z)| ≤ 2*ε j) ∧
      2*r < |dot p (f ∘ z) - dot q (f ∘ z)| := by
  have hn' := mt (finite_test he hr).mp hn
  unfold Tests PairBound see at hn'
  push_neg at hn'
  exact hn'

end Kasumi.Thermal.Free
#print axioms Kasumi.Thermal.Free.noise_box
#print axioms Kasumi.Thermal.Free.finite_test
#print axioms Kasumi.Thermal.Free.obstruction
