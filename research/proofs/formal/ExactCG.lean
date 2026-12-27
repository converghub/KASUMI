import PhaseAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Exact arithmetic CG with a user-supplied positive inner product. No
Krylov basis, conjugacy, independence or absence of breakdown is assumed.
The witness W below is used only by the proof. The iteration keeps the
ordinary three vectors x, r and p and freezes once the residual vanishes.
-/
noncomputable section
namespace Kasumi.ExactCG
open Module

structure State (E : Type*) where
  x : E
  r : E
  p : E

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A : E →ₗ[ℝ] E)

def alpha (s : State E) := B s.r s.r / B s.p (A s.p)
def residual (s : State E) := s.r - alpha B A s • A s.p
def beta (s : State E) := B (residual B A s) (residual B A s) / B s.r s.r
def nextState (s : State E) : State E :=
  ⟨s.x + alpha B A s • s.p, residual B A s, residual B A s + beta B A s • s.p⟩

def step (s : State E) : State E :=
  open Classical in if s.r = 0 then s else nextState B A s

def run (b x : E) : ℕ → State E
  | 0 => ⟨x,b-A x,b-A x⟩
  | n+1 => step B A (run b x n)

def solve (b x : E) (n : ℕ) : E := (run B A b x n).x

def enlarge (W : Submodule ℝ E) (p : E) := W ⊔ Submodule.span ℝ {p}

theorem head (W : Submodule ℝ E) (p : E) : p ∈ enlarge W p :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨1,one_smul ℝ p⟩)

theorem tail (W : Submodule ℝ E) (p : E) : W ≤ enlarge W p := le_sup_left

theorem factor {W : Submodule ℝ E} {p z : E} (hz : z ∈ enlarge W p) :
    ∃ y ∈ W, ∃ a : ℝ, y+a • p = z := by
  obtain ⟨y,hy,u,hu,h⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
  exact ⟨y,hy,a,h⟩

structure Setup (S : Submodule ℝ E) : Prop where
  bs : ∀ u v, B u v = B v u
  bp : ∀ u, u ≠ 0 → 0 < B u u
  sa : ∀ u v, B u (A v) = B v (A u)
  ap : ∀ u, u ≠ 0 → 0 < B u (A u)
  stab : ∀ u ∈ S, A u ∈ S

structure Valid (b : E) (S W : Submodule ℝ E) (s : State E) : Prop where
  correct : s.r = b-A s.x
  incl : W ≤ S
  search : s.p ∈ S
  link : s.p-s.r ∈ W
  ortho : ∀ y ∈ W, B s.r y = 0
  conj : ∀ y ∈ W, B s.p (A y) = 0
  image : ∀ y ∈ W, A y ∈ enlarge W s.p

variable {B A} {S W : Submodule ℝ E} {s : State E} {b x : E}

theorem initial (h : b-A x ∈ S) : Valid B A b S ⊥ (run B A b x 0) := by
  refine ⟨rfl,bot_le,h,?_,?_,?_,?_⟩
  · simp [run]
  · intro y hy
    rw [(Submodule.mem_bot ℝ).mp hy,map_zero]
  · intro y hy
    rw [(Submodule.mem_bot ℝ).mp hy,map_zero,map_zero]
  · intro y hy
    rw [(Submodule.mem_bot ℝ).mp hy,map_zero]
    exact Submodule.zero_mem _

theorem enlarge_le (v : Valid B A b S W s) : enlarge W s.p ≤ S :=
  sup_le v.incl ((Submodule.span_singleton_le_iff_mem _ _).mpr v.search)

theorem residual_in (v : Valid B A b S W s) : s.r ∈ enlarge W s.p := by
  have he := (enlarge W s.p).sub_mem (head _ _) (tail W s.p v.link)
  rwa [sub_sub_cancel] at he

theorem fresh (c : Setup B A S) (v : Valid B A b S W s) (hn : s.r ≠ 0) : s.p ∉ W := by
  intro hp
  have hr := W.sub_mem hp v.link
  rw [sub_sub_cancel] at hr
  exact (c.bp _ hn).ne' (v.ortho _ hr)

theorem positive (c : Setup B A S) (v : Valid B A b S W s) (hn : s.r ≠ 0) :
    0 < B s.p (A s.p) ∧ 0 < B s.r s.r ∧ 0 < alpha B A s := by
  have hp : s.p ≠ 0 := fun he => fresh c v hn (he.symm ▸ W.zero_mem)
  exact ⟨c.ap _ hp,c.bp _ hn,div_pos (c.bp _ hn) (c.ap _ hp)⟩

theorem next_ortho (c : Setup B A S) (v : Valid B A b S W s) (hn : s.r ≠ 0) :
    ∀ z ∈ enlarge W s.p, B (residual B A s) z = 0 := by
  have hr := v.ortho _ v.link
  rw [map_sub,sub_eq_zero] at hr
  have hp : B (residual B A s) s.p = 0 := by
    rw [residual,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      c.bs (A s.p),hr,alpha,div_mul_cancel₀ _ (positive c v hn).1.ne',sub_self]
  intro z hz
  obtain ⟨y,hy,a,rfl⟩ := factor hz
  rw [map_add,map_smul,hp,smul_zero,add_zero,residual,map_sub,LinearMap.sub_apply,
    map_smul,LinearMap.smul_apply,v.ortho y hy,c.bs (A s.p),c.sa,v.conj y hy,smul_zero,sub_zero]

theorem next_conj (c : Setup B A S) (v : Valid B A b S W s) (hn : s.r ≠ 0) :
    ∀ z ∈ enlarge W s.p, B (nextState B A s).p (A z) = 0 := by
  have ho := next_ortho c v hn
  have hq : B (residual B A s) (residual B A s) =
      -(alpha B A s * B (residual B A s) (A s.p)) := by
    change B (residual B A s) (s.r - alpha B A s • A s.p) = _
    rw [map_sub,map_smul,ho _ (residual_in v),zero_sub,smul_eq_mul]
  have hp : B (nextState B A s).p (A s.p) = 0 := by
    change B (residual B A s + beta B A s • s.p) (A s.p) = 0
    rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,beta,hq,alpha]
    obtain ⟨ha,hb,_⟩ := positive c v hn
    field_simp
    ring
  intro z hz
  obtain ⟨y,hy,a,rfl⟩ := factor hz
  rw [map_add,map_smul,map_add,map_smul,hp,smul_zero,add_zero]
  change B (residual B A s + beta B A s • s.p) (A y) = 0
  rw [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,v.conj y hy,
    ho _ (v.image y hy),smul_zero,add_zero]

theorem next_image (c : Setup B A S) (v : Valid B A b S W s) (hn : s.r ≠ 0) :
    ∀ z ∈ enlarge W s.p, A z ∈ enlarge (enlarge W s.p) (nextState B A s).p := by
  let U := enlarge W s.p
  let V := enlarge U (nextState B A s).p
  have hi : U ≤ V := tail _ _
  have hr : residual B A s ∈ V := by
    have h : residual B A s + beta B A s • s.p ∈ V := head U (nextState B A s).p
    have hr := V.sub_mem h (V.smul_mem (beta B A s) (hi (head _ _)))
    rwa [add_sub_cancel_right] at hr
  have hp : A s.p ∈ V := by
    apply (V.smul_mem_iff (positive c v hn).2.2.ne').mp
    have h := V.sub_mem (hi (residual_in v)) hr
    rwa [residual,sub_sub_cancel] at h
  intro z hz
  obtain ⟨y,hy,a,rfl⟩ := factor hz
  rw [map_add,map_smul]
  exact V.add_mem (hi (v.image y hy)) (V.smul_mem _ hp)

theorem advance (c : Setup B A S) (v : Valid B A b S W s) (hn : s.r ≠ 0) :
    Valid B A b S (enlarge W s.p) (nextState B A s) := by
  refine ⟨?_,enlarge_le v,?_,?_,next_ortho c v hn,next_conj c v hn,next_image c v hn⟩
  · change s.r-alpha B A s • A s.p = b-A (s.x+alpha B A s • s.p)
    rw [map_add,map_smul,v.correct,sub_add_eq_sub_sub]
  · exact S.add_mem (S.sub_mem (enlarge_le v (residual_in v))
      (S.smul_mem _ (c.stab _ v.search))) (S.smul_mem _ v.search)
  · change residual B A s + beta B A s • s.p - residual B A s ∈ _
    rw [add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (head _ _)

variable [FiniteDimensional ℝ E]

theorem progress (c : Setup B A S) (h : b-A x ∈ S) (n : ℕ) :
    ∃ W, Valid B A b S W (run B A b x n) ∧
      ((run B A b x n).r ≠ 0 → n ≤ finrank ℝ W) := by
  induction n with
  | zero => exact ⟨⊥,initial h,fun _ => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨W,v,hf⟩ := ih
    rw [run,step]
    by_cases hn : (run B A b x n).r = 0
    · rw [if_pos hn]
      exact ⟨W,v,fun he => False.elim (he hn)⟩
    rw [if_neg hn]
    have hs : W < enlarge W (run B A b x n).p :=
      lt_of_le_of_ne (tail _ _) (fun hi => fresh c v hn (hi.ge (head _ _)))
    exact ⟨_,advance c v hn,fun _ => Nat.succ_le_of_lt
      (lt_of_le_of_lt (hf hn) (Submodule.finrank_lt_finrank_of_lt hs))⟩

theorem denominators (c : Setup B A S) (h : b-A x ∈ S) (n : ℕ) :
    let s := run B A b x n
    s.r ≠ 0 → 0 < B s.p (A s.p) ∧ 0 < B s.r s.r ∧ 0 < alpha B A s := by
  obtain ⟨_,v,_⟩ := progress c h n
  exact positive c v

theorem exact (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (A : E →ₗ[ℝ] E) (b x : E) (S : Submodule ℝ E)
    (bs : ∀ u v, B u v = B v u) (bp : ∀ u, u ≠ 0 → 0 < B u u)
    (sa : ∀ u v, B u (A v) = B v (A u)) (ap : ∀ u, u ≠ 0 → 0 < B u (A u))
    (stab : ∀ u ∈ S, A u ∈ S) (start : b-A x ∈ S) (n : ℕ) (bound : finrank ℝ S ≤ n) :
    A (solve B A b x n) = b := by
  have c : Setup B A S := ⟨bs,bp,sa,ap,stab⟩
  obtain ⟨W,v,hf⟩ := progress c start n
  by_cases hn : (run B A b x n).r = 0
  · rw [v.correct] at hn
    exact (sub_eq_zero.mp hn).symm
  have hs : W < S := lt_of_le_of_ne v.incl (fun hi => fresh c v hn (hi.ge v.search))
  exact False.elim (not_lt_of_ge (bound.trans (hf hn)) (Submodule.finrank_lt_finrank_of_lt hs))

end Kasumi.ExactCG
#print axioms Kasumi.ExactCG.head
#print axioms Kasumi.ExactCG.tail
#print axioms Kasumi.ExactCG.factor
#print axioms Kasumi.ExactCG.initial
#print axioms Kasumi.ExactCG.enlarge_le
#print axioms Kasumi.ExactCG.residual_in
#print axioms Kasumi.ExactCG.fresh
#print axioms Kasumi.ExactCG.positive
#print axioms Kasumi.ExactCG.next_ortho
#print axioms Kasumi.ExactCG.next_conj
#print axioms Kasumi.ExactCG.next_image
#print axioms Kasumi.ExactCG.advance
#print axioms Kasumi.ExactCG.progress
#print axioms Kasumi.ExactCG.denominators
#print axioms Kasumi.ExactCG.exact
