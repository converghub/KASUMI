import Separation

/-! A common input set and one numerical tolerance, with expectations
only over an independent private seed. -/
noncomputable section
namespace Kasumi
open OrderLaw.Oracle (Reads)
variable {V E : Type} [DecidableEq V] [Fintype E]

theorem deterministic_risk {G : Net V E} {A : Finset V} {k : ℕ} {D : ℝ} :
    Capped G A 0 1 k D ↔
    ∃ a, Reads k a ∧ ∀ r, Input G r → loss A a r ≤ D := by
  constructor
  · rintro ⟨a,ha,hd⟩
    refine ⟨a,ha,?_⟩
    rintro r ⟨⟨f,hf,rfl⟩,hr⟩
    exact hd f (div G f) ⟨hf,fun i => by simp⟩ hr
  · rintro ⟨a,ha,hd⟩
    refine ⟨a,ha,fun f z hz hr => ?_⟩
    have he : div G f = z := funext fun i =>
      sub_eq_zero.mp (abs_nonpos_iff.mp (hz.2 i))
    rw [← he]
    exact hd (div G f) ⟨⟨f,hz.1,rfl⟩,hr⟩

namespace Grid
variable {m : ℕ}

theorem zero_lower {D : ℝ} (hm : 0 < m)
    (h : RandomCan (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m) 0 D) :
    ((2*m : ℕ) : ℝ) ≤ D := by
  let G := unitGrid (2*m) (2*m)
  let A := slab (2*m) (2*m) m
  let j : Fin m := ⟨0,hm⟩
  let r := spike m j
  have hr : Input G r := by
    refine ⟨spike_fits hm j,fun i => ?_⟩
    unfold r spike; split_ifs <;> simp
  obtain ⟨Ω,inst,μ,a,hμ,h1,ha,hd⟩ := h
  have lower (t : Ω) : 2*total A r ≤ loss A (a t) r + loss A (a t) (-r) := by
    have ht := ha t
    rw [Reads] at ht
    unfold loss
    rw [show total A (-r) = -total A r by simp [total,Finset.sum_neg_distrib], ht r (-r)]
    linarith only [le_abs_self (total A r - a t (-r)), neg_le_abs (-total A r - a t (-r))]
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun t _ => mul_le_mul_of_nonneg_left (lower t) (hμ t))
  rw [← Finset.sum_mul,h1,one_mul,show total A r = _ from spike_total hm j] at hs
  simp only [mul_add,Finset.sum_add_distrib] at hs
  have hu := hs.trans (add_le_add (hd r hr) (hd (-r) hr.neg))
  linarith only [hu]

theorem exact_budgets (hm : 3 ≤ m) :
    let G := unitGrid (2*m) (2*m)
    let A := slab (2*m) (2*m) m
    let D := shrink m ((2*m : ℕ) : ℝ)
    IsLeast {k | RandomCan G A k D} 1 ∧
    IsLeast {k | ∃ a, Reads k a ∧ ∀ r, Input G r → loss A a r ≤ D} (m*m + 2*m - 1) := by
  intro G A D
  have hm0 : 0 < m := by omega
  refine ⟨⟨(random_one hm0).1,?_⟩, ⟨deterministic_risk.mp ((matched_budget hm).mpr le_rfl),?_⟩⟩
  · intro k hk
    by_contra! ht
    have hk0 : k = 0 := by omega
    subst k
    have h := zero_lower hm0 hk
    unfold D shrink at h
    rw [le_div_iff₀ (by positivity : 0 < (m:ℝ)+1)] at h
    have hpos : 0 < ((2*m : ℕ):ℝ) := by positivity
    linarith only [h,hpos]
  · exact fun _ hk => (matched_budget hm).mp (deterministic_risk.mpr hk)

theorem example_1024 (k : ℕ) :
    let G := unitGrid 1024 1024
    let A := slab 1024 1024 512
    let D := (524288:ℝ)/513
    IsLeast {k | RandomCan G A k D} 1 ∧
    IsLeast {k | ∃ a, Reads k a ∧ ∀ r, Input G r → loss A a r ≤ D} 263167 ∧
    ((∃ d : ℝ, d < 1024 ∧ Capped G A 0 1 k d) ↔ 262656 ≤ k) ∧
    (Capped G A 0 1 k 512 ↔ 458752 ≤ k) := by
  have hb := exact_budgets (m := 512) (by decide)
  have hf := capped_first (m := 512) (k := k) (by decide)
  have hh := capped_half (m := 512) (k := k) (by decide)
  norm_num only [shrink, Nat.cast_mul, Nat.cast_ofNat] at hb hf hh
  norm_num at hb hf hh
  exact ⟨hb.1,hb.2,hf,hh⟩

end Grid
end Kasumi
#print axioms Kasumi.deterministic_risk
#print axioms Kasumi.Grid.zero_lower
#print axioms Kasumi.Grid.exact_budgets
#print axioms Kasumi.Grid.example_1024
