import PhaseAffine
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Full Krylov spaces and the exact termination index of a global
minimal-residual search. Only the restriction to the cyclic subspace
needs to be injective. No symmetry or diagonalizability is required. -/
noncomputable section
namespace Kasumi.FullKrylov
open Module
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- K₀ = 0 and Kₙ₊₁ = span(r) + A Kₙ. -/
def space (A : E →ₗ[ℝ] E) (r : E) : ℕ → Submodule ℝ E
  | 0 => ⊥
  | n+1 => Submodule.span ℝ {r} ⊔ (space A r n).map A

theorem powers (A : E →ₗ[ℝ] E) (r : E) (n : ℕ) :
    space A r n = Submodule.span ℝ {y | ∃ j : ℕ, j < n ∧ A^[j] r = y} := by
  induction n with
  | zero => simp [space]
  | succ n ih =>
    rw [space,ih,Submodule.map_span,←Submodule.span_union]
    congr 1
    ext y
    constructor
    · rintro (h | ⟨x,⟨j,hj,rfl⟩,rfl⟩)
      · exact ⟨0,Nat.zero_lt_succ _, (Set.mem_singleton_iff.mp h).symm⟩
      exact ⟨j+1,Nat.succ_lt_succ hj,Function.iterate_succ_apply' _ _ _⟩
    rintro ⟨j,hj,rfl⟩
    cases j with
    | zero => exact Or.inl rfl
    | succ j =>
      exact Or.inr ⟨_,⟨j,Nat.lt_of_succ_lt_succ hj,rfl⟩,(Function.iterate_succ_apply' _ _ _).symm⟩

theorem growing (A : E →ₗ[ℝ] E) (r : E) (n : ℕ) :
    space A r n ≤ space A r (n+1) := by
  induction n with
  | zero => exact bot_le
  | succ n ih => exact sup_le_sup_left (Submodule.map_mono ih) _

theorem contained (A : E →ₗ[ℝ] E) (r : E) (S : Submodule ℝ E)
    (stab : ∀ u ∈ S, A u ∈ S) (start : r ∈ S) (n : ℕ) :
    space A r n ≤ S := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr start) ?_
    rintro _ ⟨u,hu,rfl⟩
    exact stab u (ih hu)

theorem stops (A : E →ₗ[ℝ] E) (r : E) (n : ℕ) (h : space A r n = space A r (n+1)) :
    r ∈ space A r n ∧ ∀ u ∈ space A r n, A u ∈ space A r n := by
  constructor
  · rw [h,space]
    exact (le_sup_left : Submodule.span ℝ {r} ≤ _)
      (Submodule.subset_span (Set.mem_singleton r))
  intro u hu
  rw [h,space]
  exact (le_sup_right : (space A r n).map A ≤ _) (Submodule.mem_map_of_mem hu)

variable [FiniteDimensional ℝ E]

theorem upper (A : E →ₗ[ℝ] E) (r : E) (n : ℕ) : finrank ℝ (space A r n) ≤ n := by
  induction n with
  | zero => simp [space]
  | succ n ih =>
    have hs : finrank ℝ (Submodule.span ℝ {r}) ≤ 1 := by
      by_cases he : r = 0
      · rw [he,Submodule.span_zero_singleton]
        simp
      exact (finrank_span_singleton he).le
    rw [space]
    have hm := Submodule.finrank_map_le A (space A r n)
    have hd := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℝ {r}) ((space A r n).map A)
    omega

theorem length_or_stop (A : E →ₗ[ℝ] E) (r : E) (n : ℕ) :
    n ≤ finrank ℝ (space A r n) ∨ space A r n = space A r (n+1) := by
  induction n with
  | zero => exact Or.inl (Nat.zero_le _)
  | succ n ih =>
    by_cases he : space A r n = space A r (n+1)
    · exact Or.inr (congrArg (fun S : Submodule ℝ E => Submodule.span ℝ {r} ⊔ S.map A) he)
    exact Or.inl (Nat.succ_le_of_lt (lt_of_le_of_lt (ih.resolve_right he)
      (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (growing A r n) he))))

theorem saturation (A : E →ₗ[ℝ] E) (r : E) (S : Submodule ℝ E)
    (stab : ∀ u ∈ S, A u ∈ S) (start : r ∈ S) (n : ℕ) (bound : finrank ℝ S ≤ n) :
    space A r n = space A r (n+1) := by
  rcases length_or_stop A r n with h|h
  · exact Submodule.eq_of_le_of_finrank_le (growing A r n)
      ((Submodule.finrank_mono (contained A r S stab start (n+1))).trans (bound.trans h))
  exact h

/-- The least invariant subspace containing r. -/
def cyclic (A : E →ₗ[ℝ] E) (r : E) := space A r (finrank ℝ E)

def grade (A : E →ₗ[ℝ] E) (r : E) := finrank ℝ (cyclic A r)

theorem closed (A : E →ₗ[ℝ] E) (r : E) :
    r ∈ cyclic A r ∧ ∀ u ∈ cyclic A r, A u ∈ cyclic A r := by
  exact stops A r _ (saturation A r ⊤ (fun _ _ => trivial) trivial _ (Submodule.finrank_le _))

theorem grade_le (A : E →ₗ[ℝ] E) (r : E) (S : Submodule ℝ E)
    (stab : ∀ u ∈ S, A u ∈ S) (start : r ∈ S) :
    grade A r ≤ finrank ℝ S :=
  Submodule.finrank_mono (contained A r S stab start _)

theorem grade_iff (A : E →ₗ[ℝ] E) (r : E) (n : ℕ) :
    grade A r ≤ n ↔ space A r n = space A r (n+1) := by
  constructor
  · exact saturation A r (cyclic A r) (closed A r).2 (closed A r).1 n
  intro he
  have h := stops A r n he
  exact (grade_le A r _ h.2 h.1).trans (upper A r n)

theorem stable_space (A : E →ₗ[ℝ] E) (r : E) (n : ℕ)
    (hn : grade A r ≤ n) : space A r n = cyclic A r := by
  have h := stops A r n ((grade_iff A r n).mp hn)
  exact le_antisymm (contained A r _ (closed A r).2 (closed A r).1 n)
    (contained A r _ h.2 h.1 _)

theorem rank_formula (A : E →ₗ[ℝ] E) (r : E) (n : ℕ) :
    finrank ℝ (space A r n) = min n (grade A r) := by
  rcases le_or_gt (grade A r) n with h|h
  · rw [min_eq_right h,stable_space A r n h]
    rfl
  rw [min_eq_left h.le]
  exact le_antisymm (upper A r n)
    ((length_or_stop A r n).resolve_right (mt (grade_iff A r n).mpr (not_le.mpr h)))

theorem full_range (A : E →ₗ[ℝ] E) (S : Submodule ℝ E)
    (stab : ∀ u ∈ S, A u ∈ S) :
    S.map A = S ↔ Set.InjOn A (S : Set E) := by
  let L : S →ₗ[ℝ] S := A.restrict stab
  constructor
  · intro he
    have hs : Function.Surjective L := by
      intro y
      have h : (y:E) ∈ S.map A := he.symm ▸ y.property
      obtain ⟨x,hx,ha⟩ := Submodule.mem_map.mp h
      exact ⟨⟨x,hx⟩,Subtype.ext ha⟩
    intro u hu v hv h
    have hinj := LinearMap.injective_iff_surjective.mpr hs
    exact congrArg Subtype.val (@hinj ⟨u,hu⟩ ⟨v,hv⟩ (Subtype.ext h))
  intro hi
  have hinj : Function.Injective L := by
    intro u v huv
    exact Subtype.ext (hi u.property v.property (congrArg Subtype.val huv))
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u,hu,rfl⟩
    exact stab u hu
  intro y hy
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective hinj ⟨y,hy⟩
  exact ⟨u,u.property,congrArg Subtype.val hu⟩

/-- The first exact correction is possible exactly at the grade if A
is injective on the cyclic subspace. Otherwise no iterate is exact. -/
theorem correction_iff (A : E →ₗ[ℝ] E) (r : E) (n : ℕ) :
    (∃ d ∈ space A r n, A d = r) ↔
      grade A r ≤ n ∧ Set.InjOn A (cyclic A r : Set E) := by
  change r ∈ (space A r n).map A ↔ _
  constructor
  · intro hr
    have hm : space A r (n+1) = (space A r n).map A :=
      sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hr)
    have he : space A r n = space A r (n+1) := by
      apply Submodule.eq_of_le_of_finrank_le (growing A r n)
      rw [hm]
      exact Submodule.finrank_map_le _ _
    have hgrade := (grade_iff A r n).mpr he
    refine ⟨hgrade,(full_range _ _ (closed A r).2).mp ?_⟩
    rw [←stable_space A r n hgrade]
    exact (he.trans hm).symm
  rintro ⟨hn,hi⟩
  rw [stable_space A r n hn,(full_range _ _ (closed A r).2).mpr hi]
  exact (closed A r).1

theorem reach_iff (A : E →ₗ[ℝ] E) (b x : E) (n : ℕ) :
    (∃ d ∈ space A (b-A x) n, A (x+d) = b) ↔
      grade A (b-A x) ≤ n ∧ Set.InjOn A (cyclic A (b-A x) : Set E) := by
  rw [←correction_iff]
  simp only [map_add, eq_sub_iff_add_eq', add_comm (A x)]

theorem reach (A : E →ₗ[ℝ] E) (b x : E) (S : Submodule ℝ E)
    (inj : Function.Injective A) (stab : ∀ u ∈ S, A u ∈ S)
    (start : b-A x ∈ S) (n : ℕ) (bound : finrank ℝ S ≤ n) :
    ∃ d ∈ space A (b-A x) n, A (x+d) = b :=
  (reach_iff A b x n).mpr ⟨(grade_le A _ S stab start).trans bound,inj.injOn⟩

/-- Use the full search space. The merit function can be a norm,
a squared norm, or any other function with a strict minimum at zero. -/
def Minimizes (A : E →ₗ[ℝ] E) (b x : E) (n : ℕ) (f : E → ℝ) (d : E) :=
  d ∈ space A (b-A x) n ∧
  ∀ e ∈ space A (b-A x) n, f (b-A (x+d)) ≤ f (b-A (x+e))

omit [FiniteDimensional ℝ E] in
theorem attained (A : E →ₗ[ℝ] E) (b x : E) (n : ℕ)
    (f : E → ℝ) (fz : f 0 = 0) (fp : ∀ y, y ≠ 0 → 0 < f y)
    (sol : ∃ d ∈ space A (b-A x) n, A (x+d) = b) :
    (∃ d, Minimizes A b x n f d) ∧ (∀ d, Minimizes A b x n f d → A (x+d) = b) := by
  obtain ⟨u,hu,he⟩ := sol
  constructor
  · refine ⟨u,hu,fun e _ => ?_⟩
    rw [he,sub_self,fz]
    by_cases hz : b-A (x+e) = 0
    · rw [hz,fz]
    exact (fp _ hz).le
  intro d hd
  have h := hd.2 u hu
  rw [he,sub_self,fz] at h
  have hz : b-A (x+d) = 0 := by_contra fun hn => not_le.mpr (fp _ hn) h
  exact (sub_eq_zero.mp hz).symm

theorem gmres (A : E →ₗ[ℝ] E) (b x : E) (S : Submodule ℝ E)
    (inj : Function.Injective A) (stab : ∀ u ∈ S, A u ∈ S)
    (start : b-A x ∈ S) (n : ℕ) (bound : finrank ℝ S ≤ n)
    (f : E → ℝ) (fz : f 0 = 0) (fp : ∀ y, y ≠ 0 → 0 < f y) :
    (∃ d, Minimizes A b x n f d) ∧ (∀ d, Minimizes A b x n f d → A (x+d) = b) :=
  attained _ _ _ _ _ fz fp (reach A b x S inj stab start n bound)

theorem gmres_iff (A : E →ₗ[ℝ] E) (b x : E) (n : ℕ)
    (f : E → ℝ) (fz : f 0 = 0) (fp : ∀ y, y ≠ 0 → 0 < f y) :
    ((∃ d, Minimizes A b x n f d) ∧ (∀ d, Minimizes A b x n f d → A (x+d) = b)) ↔
      grade A (b-A x) ≤ n ∧ Set.InjOn A (cyclic A (b-A x) : Set E) := by
  rw [←reach_iff]
  refine ⟨?_,attained _ _ _ _ _ fz fp⟩
  rintro ⟨⟨d,hd⟩,he⟩
  exact ⟨d,hd.1,he d hd⟩

section Residual
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  (bs : ∀ u v, B u v = B v u)
  (bp : ∀ u, u ≠ 0 → 0 < B u u)

include bp in
theorem projection (r : E) (S : Submodule ℝ E) :
    ∃ u ∈ S, ∀ w ∈ S, B (r-u) w = 0 := by
  let L : S →ₗ[ℝ] Module.Dual ℝ S := B.domRestrict₁₂ S S
  have hi : Function.Injective L := by
    intro u v h
    apply Subtype.ext
    by_contra hn
    have hz := LinearMap.congr_fun ((map_sub L u v).trans (sub_eq_zero.mpr h)) (u-v)
    exact (bp _ (sub_ne_zero.mpr hn)).ne' hz
  have he : finrank ℝ S = finrank ℝ (Module.Dual ℝ S) := by simp
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  obtain ⟨u,hu⟩ := hs ((B r).domRestrict S)
  refine ⟨u,u.property,fun w hw => ?_⟩
  rw [map_sub,LinearMap.sub_apply]
  exact sub_eq_zero.mpr (LinearMap.congr_fun hu ⟨w,hw⟩).symm

include bs bp in
omit [FiniteDimensional ℝ E] in
theorem best_fit (r u : E) (S : Submodule ℝ E) (hu : u ∈ S)
    (orth : ∀ w ∈ S, B (r-u) w = 0) (v : E) (hv : v ∈ S) :
    B (r-u) (r-u) ≤ B (r-v) (r-v) := by
  have h := orth _ (S.sub_mem hu hv)
  have hn : 0 ≤ B (u-v) (u-v) := by
    by_cases hz : u-v=0
    · rw [hz,map_zero]
    exact (bp _ hz).le
  rw [show r-v = (r-u)+(u-v) by abel]
  simp only [map_add,LinearMap.add_apply,bs (u-v) (r-u),h]
  linarith only [hn]

/- In every search space, irrespective of rank, the projection onto
its image yields a minimizer of the squared residual norm. -/
include bs bp in
theorem exists_minimizer (A : E →ₗ[ℝ] E) (b x : E) (n : ℕ) :
    ∃ d, Minimizes A b x n (fun y => B y y) d := by
  let S := (space A (b-A x) n).map A
  obtain ⟨u,hu,ho⟩ := projection B bp (b-A x) S
  obtain ⟨d,hd,rfl⟩ := Submodule.mem_map.mp hu
  refine ⟨d,hd,fun v hv => ?_⟩
  simp only [map_add,←sub_sub]
  exact best_fit B bs bp _ _ S hu ho _ (Submodule.mem_map_of_mem hv)

omit [FiniteDimensional ℝ E] in
theorem next_residual (A : E →ₗ[ℝ] E) (b x d : E) (n : ℕ)
    (hd : d ∈ space A (b-A x) n) : b-A (x+d) ∈ space A (b-A x) (n+1) := by
  rw [space,map_add,←sub_sub]
  exact Submodule.sub_mem _ ((le_sup_left : Submodule.span ℝ {b-A x} ≤ _)
    (Submodule.subset_span (Set.mem_singleton _)))
    ((le_sup_right : (space A (b-A x) n).map A ≤ _) (Submodule.mem_map_of_mem hd))

include bs bp in
omit [FiniteDimensional ℝ E] in
theorem directional_decrease (A : E →ₗ[ℝ] E) (z : E) (hp : 0 < B z (A z)) :
    let a := B z (A z) / B (A z) (A z)
    B (z-a • A z) (z-a • A z) = B z z - (B z (A z))^2 / B (A z) (A z) ∧
    B (z-a • A z) (z-a • A z) < B z z := by
  intro a
  have hn : A z ≠ 0 := fun h => by rw [h,map_zero] at hp; exact lt_irrefl _ hp
  have hq := bp _ hn
  have he : B (z-a • A z) (z-a • A z) = B z z - (B z (A z))^2 / B (A z) (A z) := by
    simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      bs (A z) z]
    unfold a
    rw [div_mul_cancel₀ _ hq.ne']
    ring
  exact ⟨he,he.trans_lt (sub_lt_self _ (div_pos (sq_pos_of_pos hp) hq))⟩

/- Strict descent for a possibly nonsymmetric operator whose
quadratic form is positive. The current iterate can be any feasible
correction. Only the next iterate must minimize. -/
include bs bp in
omit [FiniteDimensional ℝ E] in
theorem no_stagnation (A : E →ₗ[ℝ] E) (b x d e : E) (n : ℕ)
    (ap : ∀ z, z ≠ 0 → 0 < B z (A z))
    (hd : d ∈ space A (b-A x) n) (hne : A (x+d) ≠ b)
    (he : Minimizes A b x (n+1) (fun y => B y y) e) :
    B (b-A (x+e)) (b-A (x+e)) < B (b-A (x+d)) (b-A (x+d)) := by
  let z := b-A (x+d)
  let a := B z (A z) / B (A z) (A z)
  have hz : z ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hm := he.2 (d+a • z) (Submodule.add_mem _ (growing A _ n hd)
    (Submodule.smul_mem _ a (next_residual A b x d n hd)))
  have h : b - A (x+(d+a • z)) = z - a • A z := by
    rw [←add_assoc,map_add,map_smul,←sub_sub]
  rw [h] at hm
  exact lt_of_le_of_lt hm (directional_decrease B bs bp A z (ap z hz)).2

end Residual

/-- Arbitrary fixed invertible left and right preconditioners, acting
on the correction problem with initial iterate zero. -/
def scaled (L R : E ≃ₗ[ℝ] E) (A : E →ₗ[ℝ] E) :=
  L.toLinearMap.comp (A.comp R.toLinearMap)

theorem preconditioned (A : E →ₗ[ℝ] E) (b x : E) (L R : E ≃ₗ[ℝ] E)
    (inj : Function.Injective A) (n : ℕ)
    (hn : grade (scaled L R A) (L (b-A x)) ≤ n)
    (f : E → ℝ) (fz : f 0 = 0) (fp : ∀ y, y ≠ 0 → 0 < f y) :
    let test := Minimizes (scaled L R A) (L (b-A x)) 0 n f
    (∃ d, test d) ∧ (∀ d, test d → A (x+R d) = b) := by
  have hi : Function.Injective (scaled L R A) :=
    L.injective.comp (inj.comp R.injective)
  obtain ⟨h,he⟩ := (gmres_iff (scaled L R A) (L (b-A x)) 0 n f fz fp).mpr
    ⟨by simpa only [map_zero,sub_zero] using hn,hi.injOn⟩
  refine ⟨h,fun d hd => ?_⟩
  have hh := he d hd
  rw [zero_add] at hh
  rw [map_add]
  exact (eq_sub_iff_add_eq'.mp (L.injective hh))

section Restart

/- For every restart length m, a cyclic permutation in dimension m+1
has an exact correction only at step m+1. Every shorter cycle returns
the same initial iterate, independently of the number of restarts. -/
abbrev Vector (m : ℕ) := Fin (m+1) → ℝ

def nextIndex (m : ℕ) (i : Fin (m+1)) : Fin (m+1) :=
  if h : i.val < m then ⟨i.val+1,Nat.succ_lt_succ h⟩ else 0

def shift (m : ℕ) : Vector m →ₗ[ℝ] Vector m where
  toFun y i := y (nextIndex m i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def seed (m : ℕ) : Vector m := fun i => if i=0 then 1 else 0
def norm2 (m : ℕ) (y : Vector m) := ∑ i, (y i)^2

theorem shift_injective (m : ℕ) : Function.Injective (shift m) := by
  intro u v he
  funext j
  have h : ∃ i, nextIndex m i = j := by
    by_cases hz : j = 0
    · exact ⟨⟨m,Nat.lt_succ_self _⟩,by simp [nextIndex,hz]⟩
    have hp : 0 < j.val := Nat.pos_of_ne_zero (fun h => hz (Fin.ext h))
    have hj := j.isLt
    refine ⟨⟨j.val-1,by omega⟩,?_⟩
    rw [nextIndex,dif_pos (show j.val-1<m by omega)]
    exact Fin.ext (Nat.sub_add_cancel hp)
  obtain ⟨i,rfl⟩ := h
  exact congrFun he i

theorem seed_value (m : ℕ) : norm2 m (seed m) = 1 := by simp [norm2,seed]

theorem norm2_positive (m : ℕ) (x : Vector m) (hn : x ≠ 0) : 0 < norm2 m x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem support (m n : ℕ) (d : Vector m) (hd : d ∈ space (shift m) (seed m) n)
    (i : Fin (m+1)) (hi : 0 < i.val) (h : i.val+n ≤ m+1) : d i = 0 := by
  induction n generalizing d i with
  | zero =>
    rw [space,Submodule.mem_bot] at hd
    rw [hd]; rfl
  | succ n ih =>
    rw [space] at hd
    obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hd
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hz
    have hi0 : i ≠ 0 := fun he => by rw [he] at hi; exact Nat.lt_irrefl 0 hi
    have hz0 : shift m v i = 0 := by
      by_cases hlt : i.val < m
      · change v (nextIndex m i) = 0
        rw [nextIndex,dif_pos hlt]
        exact ih v hv _ (Nat.succ_pos _) (by simp;omega)
      have hn : n = 0 := by omega
      rw [hn,space,Submodule.mem_bot] at hv
      rw [hv,map_zero]; rfl
    simp [seed,hi0,hz0]

theorem front_zero (m n : ℕ) (hn : n ≤ m) (d : Vector m)
    (hd : d ∈ space (shift m) (seed m) n) : shift m d 0 = 0 := by
  by_cases hm : 0 < m
  · change d (nextIndex m 0) = 0
    rw [nextIndex,dif_pos (show (0:Fin (m+1)).val < m from hm)]
    exact support m n d hd _ (Nat.succ_pos _) (by simp;omega)
  have hz : n=0 := by omega
  rw [hz,space,Submodule.mem_bot] at hd
  rw [hd,map_zero]; rfl

theorem cost (m n : ℕ) (hn : n ≤ m) (d : Vector m)
    (hd : d ∈ space (shift m) (seed m) n) :
    norm2 m (seed m - shift m d) = 1 + norm2 m (shift m d) := by
  rw [←seed_value m,norm2,norm2,norm2,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : i = 0
  · rw [Pi.sub_apply,he,front_zero m n hn d hd]
    ring
  simp [seed,he]

theorem stagnates (m n : ℕ) (hn : n ≤ m) (d : Vector m) :
    Minimizes (shift m) (seed m) 0 n (norm2 m) d ↔ d = 0 := by
  unfold Minimizes
  simp only [map_zero,sub_zero,zero_add]
  constructor
  · rintro ⟨hd,h⟩
    have hb := h 0 (Submodule.zero_mem _)
    rw [map_zero,sub_zero,seed_value,cost m n hn d hd] at hb
    by_contra hne
    have he : shift m d ≠ 0 := fun he => hne (shift_injective m (he.trans (map_zero _).symm))
    linarith only [hb,norm2_positive m _ he]
  rintro rfl
  refine ⟨Submodule.zero_mem _,fun e he => ?_⟩
  rw [map_zero,sub_zero,seed_value,cost m n hn e he]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem restarted (m : ℕ) (cycles : ℕ → ℕ) (x : ℕ → Vector m)
    (hx : x 0 = 0) (hlen : ∀ i, cycles i ≤ m)
    (run : ∀ i, Minimizes (shift m) (seed m) (x i) (cycles i) (norm2 m) (x (i+1)-x i)) :
    ∀ i, x i = 0 ∧ norm2 m (seed m - shift m (x i)) = 1 := by
  intro i
  have he : x i = 0 := by
    induction i with
    | zero => exact hx
    | succ n ih =>
      have h := run n
      rw [ih,sub_zero] at h
      exact (stagnates m _ (hlen n) _).mp h
  exact ⟨he,by rw [he,map_zero,sub_zero,seed_value]⟩

theorem worst_grade (m : ℕ) : grade (shift m) (seed m) = m+1 := by
  have hle : grade (shift m) (seed m) ≤ m+1 := by
    simpa only [Vector,Module.finrank_pi,Fintype.card_fin] using
      (Submodule.finrank_le (cyclic (shift m) (seed m)))
  refine le_antisymm hle (Nat.succ_le_of_lt (lt_of_not_ge ?_))
  intro h
  obtain ⟨d,hd,ha⟩ := (correction_iff (shift m) (seed m) m).mpr ⟨h,(shift_injective m).injOn⟩
  have he := front_zero m m le_rfl d hd
  rw [ha] at he
  simp [seed] at he

theorem unrestarted (m : ℕ) :
    (∃ d, Minimizes (shift m) (seed m) 0 (m+1) (norm2 m) d) ∧
    (∀ d, Minimizes (shift m) (seed m) 0 (m+1) (norm2 m) d → shift m (0+d) = seed m) := by
  apply (gmres_iff _ _ _ _ _ (by simp [norm2]) (norm2_positive m)).mpr
  rw [map_zero,sub_zero,worst_grade]
  exact ⟨le_rfl,(shift_injective m).injOn⟩

end Restart

/-- For a possibly singular operator every consistent right hand side
is reachable exactly when A is injective on its own image. The common
upper bound can then be taken to be the rank instead of the dimension. -/
theorem all_consistent_iff (A : E →ₗ[ℝ] E) :
    (∀ b ∈ LinearMap.range A, ∀ x : E,
      ∃ d ∈ space A (b-A x) (finrank ℝ (LinearMap.range A)), A (x+d) = b) ↔
    Set.InjOn A (LinearMap.range A : Set E) := by
  constructor
  · intro h u hu v hv he
    have hr := h (u-v) ((LinearMap.range A).sub_mem hu hv) 0
    rw [map_zero,sub_zero] at hr
    obtain ⟨d,hd,ha⟩ := hr
    rw [zero_add] at ha
    have hi := ((correction_iff A (u-v) _).mp ⟨d,hd,ha⟩).2
    apply sub_eq_zero.mp
    exact hi (closed A (u-v)).1 (Submodule.zero_mem _) (by rw [map_sub,he,sub_self,map_zero])
  intro hi b hb x
  have hs : ∀ u ∈ LinearMap.range A, A u ∈ LinearMap.range A :=
    fun u _ => ⟨u,rfl⟩
  have hr := (LinearMap.range A).sub_mem hb (LinearMap.mem_range_self A x)
  exact (reach_iff _ _ _ _).mpr
    ⟨grade_le _ _ _ hs hr,hi.mono (contained A _ _ hs hr _)⟩

def nilpotentPair : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun y := (y.2,0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- A consistent singular system whose nonzero residual is in the
kernel. No full Krylov search length can correct it from zero. -/
theorem consistent_unreachable :
    nilpotentPair (0,1) = (1,0) ∧
    ∀ n : ℕ, ¬∃ d ∈ space nilpotentPair (1,0) n, nilpotentPair d = (1,0) := by
  refine ⟨rfl,fun n hs => ?_⟩
  have hi := ((correction_iff _ _ n).mp hs).2
  have h : ((1,0) : ℝ × ℝ) = 0 :=
    hi (closed nilpotentPair (1,0)).1 (Submodule.zero_mem _) rfl
  simpa using congrArg Prod.fst h

end Kasumi.FullKrylov
#print axioms Kasumi.FullKrylov.powers
#print axioms Kasumi.FullKrylov.growing
#print axioms Kasumi.FullKrylov.contained
#print axioms Kasumi.FullKrylov.stops
#print axioms Kasumi.FullKrylov.upper
#print axioms Kasumi.FullKrylov.length_or_stop
#print axioms Kasumi.FullKrylov.saturation
#print axioms Kasumi.FullKrylov.closed
#print axioms Kasumi.FullKrylov.grade_le
#print axioms Kasumi.FullKrylov.grade_iff
#print axioms Kasumi.FullKrylov.stable_space
#print axioms Kasumi.FullKrylov.rank_formula
#print axioms Kasumi.FullKrylov.full_range
#print axioms Kasumi.FullKrylov.correction_iff
#print axioms Kasumi.FullKrylov.reach_iff
#print axioms Kasumi.FullKrylov.reach
#print axioms Kasumi.FullKrylov.attained
#print axioms Kasumi.FullKrylov.gmres
#print axioms Kasumi.FullKrylov.gmres_iff
#print axioms Kasumi.FullKrylov.projection
#print axioms Kasumi.FullKrylov.best_fit
#print axioms Kasumi.FullKrylov.exists_minimizer
#print axioms Kasumi.FullKrylov.next_residual
#print axioms Kasumi.FullKrylov.directional_decrease
#print axioms Kasumi.FullKrylov.no_stagnation
#print axioms Kasumi.FullKrylov.preconditioned
#print axioms Kasumi.FullKrylov.shift_injective
#print axioms Kasumi.FullKrylov.seed_value
#print axioms Kasumi.FullKrylov.norm2_positive
#print axioms Kasumi.FullKrylov.support
#print axioms Kasumi.FullKrylov.front_zero
#print axioms Kasumi.FullKrylov.cost
#print axioms Kasumi.FullKrylov.stagnates
#print axioms Kasumi.FullKrylov.restarted
#print axioms Kasumi.FullKrylov.worst_grade
#print axioms Kasumi.FullKrylov.unrestarted
#print axioms Kasumi.FullKrylov.all_consistent_iff
#print axioms Kasumi.FullKrylov.consistent_unreachable
