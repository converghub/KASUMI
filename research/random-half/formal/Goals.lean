import Calibration

/-! Error certificates for all nondecreasing recalibrations of a fixed
adjoint score. For a fixed sample set they share one worst input and
one assignment of labels. The chosen sample set still costs k in total. -/
noncomputable section
namespace Kasumi
open OrderLaw.Oracle (value Reads reads_on path)
variable {V E T : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : Net V E} {w u err : V → ℝ} {f : E → ℝ} {k : ℕ}

omit [Fintype V] in
theorem Tight.transform (h : Tight G w u err f) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    Tight G (φ ∘ w) (φ ∘ u) err f :=
  ⟨fun e h' => h.1 e (lt_of_not_ge fun hn => (not_le.mpr h') (hφ hn)),
   fun e h' => h.2.1 e (lt_of_not_ge fun hn => (not_le.mpr h') (hφ hn)),
   fun i h' => h.2.2.1 i (lt_of_not_ge fun hn => (not_le.mpr h') (hφ hn)),
   fun i h' => h.2.2.2 i (lt_of_not_ge fun hn => (not_le.mpr h') (hφ hn))⟩

private theorem edge_pairing (G : Net V E) (f : E → ℝ) (w u : V → ℝ) :
    value w (div G f) = (∑ e, (u (G.src e)-u (G.dst e))* f e) +
      ∑ i, (w i - u i)*div G f i := by
  rw [← green_identity]
  simp only [value,sub_mul,Finset.sum_sub_distrib]
  ring

theorem Tight.exact (h : Tight G w u err f) :
    value w (div G f) = objective G w u err := by
  rw [edge_pairing G f w u, objective, variation]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl (fun e _ => ?_)
    rcases lt_trichotomy (u (G.src e)) (u (G.dst e)) with hl|hl|hl
    · rw [h.2.1 e hl,abs_of_neg (sub_neg.mpr hl)]; ring
    · simp [hl]
    · rw [h.1 e hl,abs_of_pos (sub_pos.mpr hl),mul_comm]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rcases lt_trichotomy (w i) (u i) with hl|hl|hl
    · rw [h.2.2.2 i hl,abs_of_neg (sub_neg.mpr hl)]; ring
    · simp [hl]
    · rw [h.2.2.1 i hl,abs_of_pos (sub_pos.mpr hl),mul_comm]

theorem goal_error {z : V → ℝ} (h : Report G err f z) (w u : V → ℝ) :
    |value w (div G f) - value (w-u) z| ≤ objective G w u err := by
  rw [edge_pairing G f w u, add_sub_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro e _
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (h.1 e) (abs_nonneg _)
  · rw [value, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [Pi.sub_apply, ← mul_sub, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.2 i) (abs_nonneg _)

/-- A single adaptive algorithm must report all the transformed goals. -/
def Joint (G : Net V E) (w err : V → ℝ) (φ : T → ℝ → ℝ) (k : ℕ) (D : T → ℝ) : Prop :=
  ∃ alg : (V → ℝ) → (T → ℝ), Reads k alg ∧
    ∀ f z, Report G err f z → ∀ t, |value (φ t ∘ w) (div G f) - alg z t| ≤ D t

/-- Even an infinite family can be tested by one assignment of the
original finite label set. The budget applies before t is chosen. -/
theorem joint_iff (he : ∀ i, 0 ≤ err i) {φ : T → ℝ → ℝ} (hφ : ∀ t, Monotone (φ t))
    {D : T → ℝ} :
    Joint G w err φ k D ↔
    ∃ u, (∀ i, u i ∈ labels w) ∧ (edit w u).card ≤ k ∧
      ∀ t, objective G (φ t ∘ w) (φ t ∘ u) err ≤ D t := by
  constructor
  · rintro ⟨alg,ha,hd⟩
    obtain ⟨S,hs,hp⟩ := path ha 0
    obtain ⟨u,f,hl,hsub,hf,hsz,ht⟩ := calibration G w S err he
    obtain ⟨z,hz,hzero⟩ := invisible he hf hsz
    obtain ⟨hn,hop⟩ := reverse_report hz
    refine ⟨u,hl,(Finset.card_le_card hsub).trans hs,fun t => ?_⟩
    have h1 := (abs_le.mp (hd f z hz t)).2
    have h2 := (abs_le.mp (hd (-f) (-z) hn t)).1
    have hneg : value (φ t ∘ w) (div G (-f)) = - value (φ t ∘ w) (div G f) := by
      have hdiv (i) : div G (-f) i = -div G f i := by simpa [total] using hop {i}
      simp only [value,hdiv,mul_neg,Finset.sum_neg_distrib]
    have hv := (ht.transform (hφ t)).exact
    rw [hp z hzero,hv] at h1
    rw [hp (-z) (fun i hi => by simp [hzero i hi]),hneg,hv] at h2
    linarith only [h1,h2]
  · rintro ⟨u,_,hk,hD⟩
    refine ⟨fun z t => value (φ t ∘ w - φ t ∘ u) z, ?_,
      fun _ _ hz t => (goal_error hz _ _).trans (hD t)⟩
    apply reads_on hk
    intro z z' heq
    funext t
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : w i = u i
    · simp [hi]
    · rw [heq i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩)]

omit [Fintype V] [DecidableEq V] in
private theorem map_reads {U : Type} {a : (V → ℝ) → T}
    (ha : Reads k a) (g : T → U) : Reads k (fun z => g (a z)) := by
  induction k generalizing a with
  | zero =>
    rw [Reads] at ha ⊢
    exact fun z u => congrArg g (ha z u)
  | succ k ih =>
    rw [Reads] at ha ⊢
    rcases ha with h | ⟨i,b,hb,he⟩
    · exact Or.inl fun z u => congrArg g (h z u)
    exact Or.inr ⟨i,fun v z => g (b v z),fun v => ih (hb v),fun z => congrArg g (he z)⟩

/-- The scalar case. -/
theorem goal_iff (he : ∀ i, 0 ≤ err i) {D : ℝ} :
    GoalCan G w err k D ↔
    ∃ u, (∀ i, u i ∈ labels w) ∧ (edit w u).card ≤ k ∧ objective G w u err ≤ D := by
  constructor
  · rintro ⟨alg,ha,hd⟩
    have hj : Joint G w err (fun _ : Unit => id) k (fun _ => D) := by
      refine ⟨fun z _ => alg z, ?_, fun f z hz _ => hd f z hz⟩
      exact map_reads ha (fun r (_ : Unit) => r)
    obtain ⟨u,hl,hk,h⟩ := (joint_iff he (fun _ => monotone_id)).mp hj
    exact ⟨u,hl,hk,h ()⟩
  · rintro ⟨u,hl,hk,hD⟩
    have hj : Joint G w err (fun _ : Unit => id) k (fun _ => D) :=
      (joint_iff he (fun _ => monotone_id)).mpr ⟨u,hl,hk,fun _ => hD⟩
    obtain ⟨alg,ha,hd⟩ := hj
    exact ⟨fun z => alg z (),map_reads ha (fun r => r ()),fun f z hz => hd f z hz ()⟩

end Kasumi
#print axioms Kasumi.joint_iff
#print axioms Kasumi.goal_iff
#print axioms Kasumi.Tight.exact
