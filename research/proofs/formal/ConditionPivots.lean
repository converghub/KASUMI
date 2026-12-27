import ConditionExtrema

/-! A finite list of polynomial barriers for the PSD cone. A nonzero pivot needs only its positive Schur branch. An identically zero pivot needs only the zero-row branch. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {l u : ℝ} {p : Pol} {ps qs : List Pol} {B : ℕ → Box ℚ}

def Free (ps : List Pol) (x : ℝ) := ∀ p∈ps, E p x=0 → trim p=[]

def pivots : (n : ℕ) → PM n → List Pol
  | 0, _ => []
  | n+1, A =>
    if trim (first A)=[] then vanish A ++ pivots n (rest A)
    else first A :: pivots n (project (reduce A)).get

def pencil (L : System n) := L.flatMap fun A => pivots n (project (line A)).get

theorem zero_trim (h : trim p=[]) (x : ℝ) : E p x=0 := by
  rw [←trimmed p x,h,E]

theorem free_cons : Free (p::ps) x ↔ (E p x=0 → trim p=[]) ∧ Free ps x :=
  List.forall_mem_cons

theorem free_append : Free (ps++qs) x ↔ Free ps x ∧ Free qs x :=
  List.forall_mem_append

theorem stays_pos (h : 0<E p x) : ∀ᶠ y in 𝓝 x, 0<E p y :=
  (continuous_E p).continuousAt (lt_mem_nhds h)

theorem pivot_interior (A : PM n) (hh : Positive (value A x)) (hf : Free (pivots n A) x) :
    ∀ᶠ y in 𝓝 x, Positive (value A y) := by
  induction n with
  | zero => exact Eventually.of_forall fun y => positive_zero _
  | succ n ih =>
    rw [pivots] at hf
    split at hf
    · rename_i hz
      obtain ⟨h₁,h₂⟩ := free_append.mp hf
      obtain ⟨h₃,h₄⟩ := (remove_zero (zero_trim hz x)).mp hh
      filter_upwards [ih _ h₄ h₂] with y hy
      exact (remove_zero (zero_trim hz y)).mpr
        ⟨fun p hp => zero_trim (h₁ p hp (h₃ p hp)) y,hy⟩
    rename_i hn
    rw [projected,free_cons] at hf
    have hp : 0<E (first A) x := lt_of_le_of_ne (diagonal hh) fun he => hn (hf.1 he.symm)
    filter_upwards [ih _ ((remove_pos hp).mp hh) hf.2,stays_pos hp] with y hy h₁
    exact (remove_pos h₁).mpr hy

theorem pencil_interior (hh : Fits L x) (hf : Free (pencil L) x) :
    ∀ᶠ y in 𝓝 x, Fits L y := by
  induction L with
  | nil => simp [Fits,Kind]
  | cons A L ih =>
    have hv : pencil (A::L)=pivots _ (line A)++pencil L := by simp [pencil,projected]
    rw [hv,free_append] at hf
    rw [fits_cons] at hh
    filter_upwards [pivot_interior _ hh.1 hf.1,ih hh.2 hf.2] with y h₁ h₂
    exact (fits_cons ..).mpr ⟨h₁,h₂⟩

end Kasumi.Condition
#print axioms Kasumi.Condition.zero_trim
#print axioms Kasumi.Condition.free_cons
#print axioms Kasumi.Condition.free_append
#print axioms Kasumi.Condition.stays_pos
#print axioms Kasumi.Condition.pivot_interior
#print axioms Kasumi.Condition.pencil_interior
