import FreeSparseSchedule

/-! The unknown active rates may come from any fixed design in WP 22.
Restrict the number of distinct rates in the initial transverse energy.
The recovery threshold persists even for predictors using the entire
side record and the measured heat fields at all spatial positions. -/
noncomputable section
namespace Kasumi.Thermal.Free
open Finset PhaseAffine
open Continuum (X)
open StiffPhase (EOS)

variable {I J : Type*} {L p : I → ℝ} {s : ℕ} {H G : ℝ → ℝ}

/-- At most `s` distinct rates carry positive initial modal energy.
Repetitions in the underlying catalogue count only once. -/
def Active (s : ℕ) (L p : I → ℝ) :=
  ∃ C : Fin s → ℝ, (∀ j, C j ∈ Set.range L) ∧ ∀ i, p i ≠ 0 → L i ∈ Set.range C

variable [Fintype I] {g : Phase I → EOS} {k : Graph I} {M : ℝ}

theorem active_sparse (hp : Prob p) (ha : Active s L p) : Sparse s (Set.range L) (signal L p) := by
  classical
  obtain ⟨C,hC,h⟩ := ha
  obtain ⟨i₀,_,hi₀⟩ := exists_ne_zero_of_sum_ne_zero (hp.2.trans_ne one_ne_zero)
  obtain ⟨j₀,_⟩ := h i₀ hi₀
  have hslot (i) : ∃ j, p i ≠ 0 → C j = L i := by
    by_cases hi : p i ≠ 0
    · obtain ⟨j,hj⟩ := h i hi
      exact ⟨j,fun _ => hj⟩
    exact ⟨j₀,fun hi' => (hi hi').elim⟩
  choose e he using hslot
  obtain ⟨q,hq,he'⟩ := shift_catalogue C e hp
  refine ⟨C,q,hC,hq,fun T _ => ?_⟩
  rw [he']
  unfold signal dot
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : p i = 0
  · simp [hi]
  · simp only [Function.comp_apply,he i hi]

/-- Lift any blind candidate to actual modes of the fixed graph without
increasing its active rate budget. -/
theorem sparse_active (h : Sparse s (Set.range L) H) :
    ∃ p, Prob p ∧ Active s L p ∧ ∀ T, 0 ≤ T → H T = signal L p T := by
  classical
  obtain ⟨C,q,hC,hq,he⟩ := h
  choose e he' using hC
  let p := fun i => ∑ j, if e j = i then q j else 0
  refine ⟨p,⟨fun i => sum_nonneg fun j _ => ite_nonneg (hq.1 j) le_rfl,?_⟩,
    ⟨C,fun j => ⟨e j,he' j⟩,?_⟩,fun T hT => ?_⟩
  · unfold p
    rw [sum_comm]
    simp [hq.2]
  · intro i hi
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hi
    have hij : e j = i := by
      apply Classical.byContradiction
      intro hne
      exact hj (if_neg hne)
    exact ⟨j,(he' j).symm.trans (congrArg L hij)⟩
  · rw [he T hT]
    simp only [signal,dot,p,sum_mul]
    rw [sum_comm (f:=fun i j => (if e j = i then q j else 0) * response (L i) T)]
    simp [ite_mul,he']

/-- A condition on the initial slip, not on measured heat. -/
def SparseFlow (s : ℕ) (L : I → ℝ) (g : Phase I → EOS) (M : ℝ) (k : Graph I)
    (u : Fluid (Phase I)) :=
  Realized g M k u ∧ ∃ z a c, Layout (lab g M) z u ∧ z 0 = sumWave a c ∧
    Prob (weights a c) ∧ Active s L (weights a c)

theorem sparse_history (hk : Design L k) {u : Fluid (Phase I)}
    (hu : SparseFlow s L g M k u) (x : X) :
    Sparse s (Set.range L) (cumulative k u x) := by
  obtain ⟨hr,z,a,c,hl,h0,hw,ha⟩ := hu
  have hd := forced hr.1.1 hl
  obtain ⟨C,p,hC,hp,he⟩ := active_sparse hw ha
  refine ⟨C,p,hC,hp,fun T hT => ?_⟩
  rw [drops hk.law hl hd x hT,unique hk.law hd (propagation hk a c)
    (h0.trans (initial _ _ _).symm) hT,h0,signal_identity,he T hT]

theorem sparse_twins (hk : Design L k) (hc : ∀ i, (g i).cv = 1) (hM : 0 ≤ M)
    (hH : Sparse s (Set.range L) H) (hG : Sparse s (Set.range L) G) :
    ∃ u v, SparseFlow s L g M k u ∧ SparseFlow s L g M k v ∧ read g u = read g v ∧
      ∀ x t, 0 ≤ t → cumulative k u x t = H t ∧ cumulative k v x t = G t := by
  obtain ⟨p,hp,ha,he⟩ := sparse_active hH
  obtain ⟨q,hq,hb,hf⟩ := sparse_active hG
  obtain ⟨h₁,h₂⟩ := marginals hp hq
  let a := transport p q
  have hp' : Prob (weights a 0) := h₁.symm ▸ hp
  have hq' : Prob (weights 0 a) := h₂.symm ▸ hq
  refine ⟨_,_,⟨realize hk hc hM hp',_,a,0,layout _ _ _,initial _ _ _,hp',?_⟩,
    ⟨realize hk hc hM hq',_,0,a,layout _ _ _,initial _ _ _,hq',?_⟩,?_,fun x t ht => ?_⟩
  · exact h₁.symm ▸ ha
  · exact h₂.symm ▸ hb
  · rw [visible L g _ _ _ (bounded hk hp'),visible L g _ _ _ (bounded hk hq')]
    simp only [signs]
  · rw [realizes_signal hk g M (a:=a) (c:=0) x ht,realizes_signal hk g M (a:=0) (c:=a) x ht,
      he t ht,hf t ht,h₁,h₂]
    exact ⟨rfl,rfl⟩

/-- A predictor can depend on the graph, the nonthermal side record and
all measured spatial fields. -/
def FlowRead (s : ℕ) (L : I → ℝ) (g : Phase I → EOS) (M : ℝ) (k : Graph I)
    (t : J → ℝ) (T : ℝ) :=
  ∃ R : Readout I → (X → J → ℝ) → X → ℝ, ∀ u, SparseFlow s L g M k u →
    ∀ x, R (read g u) (fun y j => cumulative k u y (t j)) x = cumulative k u x T

theorem sparse_exact (hk : Design L k) (hc : ∀ i, (g i).cv = 1) (hM : 0 ≤ M)
    {t : J → ℝ} {T : ℝ} (ht : ∀ j, 0 ≤ t j) (hT : 0 ≤ T) :
    FlowRead s L g M k t T ↔ CanRead s (Set.range L) t T := by
  constructor
  · rintro ⟨R,hR⟩
    apply canRead_iff.mpr
    intro H G hH hG h
    obtain ⟨u,v,hu,hv,hr,he⟩ := sparse_twins hk hc hM hH hG
    have hy : (fun y j => cumulative k u y (t j)) = (fun y j => cumulative k v y (t j)) := by
      funext y j
      exact (he y _ (ht j)).1.trans ((h j).trans (he y _ (ht j)).2.symm)
    rw [←(he 0 T hT).1,←(he 0 T hT).2,←hR u hu,←hR v hv,hy,hr]
  · rintro ⟨R,hR⟩
    exact ⟨fun _ y x => R (y x),fun _ hu x => hR _ (sparse_history hk hu x)⟩

/-- Exact necessary and sufficient criterion, including repeated
catalogue entries, duplicate times and trivial observation targets. -/
theorem sparse_flow_threshold [Fintype J] (hk : Design L k) (hc : ∀ i, (g i).cv = 1)
    (hM : 0 ≤ M) {t : J → ℝ} {T : ℝ} (ht : ∀ j, 0 ≤ t j) (hT : 0 ≤ T) :
    FlowRead s L g M k t T ↔ T = 0 ∨ T ∈ Set.range t ∨
       2*s ≤ (times t).card + 1 ∨ (Set.range L).encard ≤ ↑((times t).card + 1) :=
  (sparse_exact hk hc hM ht hT).trans (sparse_schedule ht hT)

end Kasumi.Thermal.Free
#print axioms Kasumi.Thermal.Free.active_sparse
#print axioms Kasumi.Thermal.Free.sparse_active
#print axioms Kasumi.Thermal.Free.sparse_history
#print axioms Kasumi.Thermal.Free.sparse_twins
#print axioms Kasumi.Thermal.Free.sparse_exact
#print axioms Kasumi.Thermal.Free.sparse_flow_threshold
