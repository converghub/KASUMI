import Lottery

/-! Deterministic postprocessing, preprocessing, and the hard path budget. -/
noncomputable section
namespace OrderLaw.Oracle.Reads
variable {V β γ : Type} {k l : ℕ} {a : (V → ℝ) → β}

theorem map (h : Reads k a) (g : β → γ) : Reads k (fun r => g (a r)) := by
  induction k generalizing a with
  | zero =>
    rw [Reads] at *
    exact fun r u => congrArg g (h r u)
  | succ k ih =>
    rw [Reads] at *
    rcases h with h | ⟨i,f,hf,he⟩
    · exact Or.inl (fun r u => congrArg g (h r u))
    exact Or.inr ⟨i,fun x r => g (f x r),fun x => ih (hf x),fun r => congrArg g (he r)⟩

theorem localMap (h : Reads k a) (T : V → ℝ → ℝ) :
    Reads k (fun r => a (fun i => T i (r i))) := by
  induction k generalizing a with
  | zero =>
    rw [Reads] at *
    exact fun _ _ => h _ _
  | succ k ih =>
    rw [Reads] at *
    rcases h with h | ⟨i,f,hf,he⟩
    · exact Or.inl (fun _ _ => h _ _)
    exact Or.inr ⟨i,fun x r => f (T i x) (fun j => T j (r j)),
      fun x => ih (hf _),fun _ => he _⟩

theorem weaken (h : Reads k a) (hl : k ≤ l) : Reads l a := by
  induction k generalizing a l with
  | zero =>
    rw [Reads] at h
    cases l with
    | zero => exact h
    | succ => exact Or.inl h
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [Reads] at h ⊢
      exact h.imp_right fun ⟨i,f,hf,he⟩ =>
        ⟨i,f,fun x => ih (hf x) (by omega),he⟩

theorem bind (h : Reads k a) {f : β → (V → ℝ) → γ} (hf : ∀ b, Reads l (f b)) :
    Reads (k+l) (fun r => f (a r) r) := by
  induction k generalizing a with
  | zero =>
    rw [Reads] at h
    rw [zero_add]
    have ha : (fun r => f (a r) r) = f (a 0) := by
      funext r; exact congrArg (fun b => f b r) (h r 0)
    rw [ha]
    exact hf _
  | succ k ih =>
    rw [Reads] at h
    rcases h with h|⟨i,g,hg,he⟩
    · have ha : (fun r => f (a r) r) = f (a 0) := by
        funext r; exact congrArg (fun b => f b r) (h r 0)
      rw [ha]
      exact (hf _).weaken (by omega)
    rw [Nat.succ_add,Reads]
    exact Or.inr ⟨i,fun x r => f (g x r) r,fun x => ih (hg x),
      fun r => congrArg (fun b => f b r) (he r)⟩

end OrderLaw.Oracle.Reads

namespace Kasumi
variable {V E : Type} [DecidableEq V] [Fintype E]
  {G : Net V E} {A : Finset V} {k l : ℕ} {D D' : ℝ}

theorem RandomCan.mono (h : RandomCan G A k D) (hl : k ≤ l) (hD : D ≤ D') :
    RandomCan G A l D' := by
  obtain ⟨Ω,inst,μ,a,hμ,h1,ha,he⟩ := h
  exact ⟨Ω,inst,μ,a,hμ,h1,fun i => (ha i).weaken hl,fun r hr => (he r hr).trans hD⟩

def clip (C x : ℝ) := max (-C) (min C x)

theorem clip_bound {C : ℝ} (hC : 0 ≤ C) (x : ℝ) : |clip C x| ≤ C := by
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_loss {C F : ℝ} (hF : |F| ≤ C) (x : ℝ) : |F - clip C x| ≤ |F - x| := by
  obtain ⟨hn,hp⟩ := abs_le.mp hF
  unfold clip
  rcases le_total C x with h|h
  · rw [min_eq_left h,max_eq_right (hn.trans hp),abs_of_nonpos (sub_nonpos.mpr hp),
      abs_of_nonpos (sub_nonpos.mpr (hp.trans h))]
    linarith
  rw [min_eq_right h]
  rcases le_total (-C) x with h'|h'
  · rw [max_eq_right h']
  rw [max_eq_left h',abs_of_nonneg (sub_nonneg.mpr hn),
    abs_of_nonneg (sub_nonneg.mpr (h'.trans hn))]
  linarith

end Kasumi
#print axioms OrderLaw.Oracle.Reads.bind
#print axioms Kasumi.RandomCan.mono
