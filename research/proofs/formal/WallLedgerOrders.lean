import WallLedgerStages

/-! Conditional order identification from stored data. Counts refer to
open faces only. The common-order model and the independent-per-face
relaxation are separate hypotheses. -/

noncomputable section
namespace Kasumi.WallLedger
open Kasumi.PressureWork Finset

variable {E A K : Type*} [Fintype E] [DecidableEq A]

def failures (axis : E → A) (ok : E → K → Prop) (a : A) (k : K) : ℕ := by
  classical
  exact (univ.filter fun e => axis e = a ∧ ¬ ok e k).card

def consistent (axis : E → A) (ok : E → K → Prop) (policy : A → K) :=
  ∀ e, ok e (policy (axis e))

theorem detects (axis : E → A) (ok : E → K → Prop) (a : A) (k : K) :
    0 < failures axis ok a k ↔ ∃ e, axis e = a ∧ ¬ok e k := by
  classical
  simp [failures,Finset.card_pos,Finset.Nonempty]

theorem uniform_unique (axis : E → A) (ok : E → K → Prop) (std : K)
    (hgood : ∀ e, ok e std) (hbad : ∀ a k, k ≠ std → 0 < failures axis ok a k)
    (policy : A → K) :
    consistent axis ok policy ↔ policy = fun _ => std := by
  constructor
  · intro h
    funext a
    by_contra hn
    obtain ⟨e,he,hne⟩ := (detects axis ok _ _).mp (hbad a _ hn)
    exact hne (he ▸ h e)
  rintro rfl
  exact hgood

variable (w : Vec E) (ok : E → K → Prop) (val : E → K → ℝ)

def options := {x : ℝ | ∃ f : E → K, (∀ e, ok e (f e)) ∧
  sqN w (fun e => val e (f e)) / 2 = x}

def extremizers (l u : E → K) :=
  (∀ e, ok e (l e)) ∧ (∀ e, ok e (u e)) ∧
  ∀ e k, ok e k → (val e (l e))^2 ≤ (val e k)^2 ∧ (val e k)^2 ≤ (val e (u e))^2

theorem independent_faces (hw : ∀ e, 0 ≤ w e) {l u : E → K}
    (he : extremizers ok val l u) :
    IsLeast (options w ok val) (sqN w (fun e => val e (l e))/2) ∧
    IsGreatest (options w ok val) (sqN w (fun e => val e (u e))/2) := by
  refine ⟨⟨⟨l,he.1,rfl⟩,?_⟩,⟨⟨u,he.2.1,rfl⟩,?_⟩⟩
  · rintro _ ⟨f,hf,rfl⟩
    rw [sq_sum,sq_sum]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (he.2.2 e _ (hf e)).1 (hw e))
  rintro _ ⟨f,hf,rfl⟩
  rw [sq_sum,sq_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (he.2.2 e _ (hf e)).2 (hw e))

variable {V : Type*} [Fintype V] (g : Mesh V E)
  {u h : Vec E} {p : Vec V}

theorem order_interval (hu : Cert g u p h) {l b : ℝ}
    (hl : IsLeast (options (R g) ok val) l)
    (hb : IsGreatest (options (R g) ok val) b) {f : E → K}
    (hf : ∀ e, ok e (f e)) (v : Vec E) :
    let z := fun e => val e (f e)
    let cc := sqN (R g) (corrected g u p)
    let lo := retainedLo cc (sqN (R g) h)
    let hi := retainedHi cc (sqN (R g) u)
    l-hi ≤ kinetic g u z/2 ∧ kinetic g u z/2 ≤ b-lo ∧
    sqN (R g) v/2-b ≤ work g z v ∧ work g z v ≤ sqN (R g) v/2-l := by
  have hm : sqN (R g) (fun e => val e (f e))/2 ∈ options (R g) ok val :=
    ⟨f,hf,rfl⟩
  obtain ⟨h₁,h₂⟩ := kept g hu
  dsimp only [kinetic,work]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hl.2 hm,hb.2 hm,h₁,h₂]

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.detects
#print axioms Kasumi.WallLedger.uniform_unique
#print axioms Kasumi.WallLedger.independent_faces
#print axioms Kasumi.WallLedger.order_interval
