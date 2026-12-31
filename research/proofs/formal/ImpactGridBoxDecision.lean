import ImpactGridBoxThreshold

/-!
Double precision until the first conclusive comparison. At threshold zero
the strict analytic damping sign also handles a gap too small to expand.
The search is total for each request. A finite transcript can be checked
by reduction independently of the termination argument.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

def precision (i : ℕ) := 64 * 2^i

def attempt (r : Request) (o : Reading) (q : ℚ) (i : ℕ) : Option Ordering :=
  if o = .damping ∧ q = 0 then some .lt
  else inspect (enclosure r o (precision i)) q

theorem attempt_correct {r : Request} {o : Reading} {q : ℚ} {i : ℕ} {v : Ordering}
    (he : attempt r o q i = some v) : Compares (reading r o) q v := by
  rw [attempt] at he
  split at he
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    cases he
    simp only [Compares,reading,Rat.cast_zero]
    exact (damping_bounds (cast_pos r.positive r.grid) r.grid.steps r.grid.j).2
  exact inspect_correct (reading_holds _ _ _) he

theorem terminates (r : Request) (o : Reading) (q : ℚ) :
    ∃ i, (attempt r o q i).isSome = true := by
  obtain ⟨p,hp⟩ := eventually_decides r o q
  refine ⟨p,?_⟩
  rw [attempt]
  split
  · rfl
  exact hp _ ((Nat.lt_two_pow_self (n:=p)).le.trans
    (le_mul_of_one_le_left (Nat.zero_le _) (by decide : 1 ≤ 64)))

structure Decision where
  stage : ℕ
  order : Ordering
  deriving DecidableEq, Repr

def resolve (r : Request) (o : Reading) (q : ℚ) : Decision :=
  let i := Nat.find (terminates r o q)
  ⟨i, (attempt r o q i).get (Nat.find_spec (terminates r o q))⟩

theorem resolved (r : Request) (o : Reading) (q : ℚ) :
    attempt r o q (resolve r o q).stage = some (resolve r o q).order :=
  (Option.some_get (Nat.find_spec (terminates r o q))).symm

theorem resolve_correct (r : Request) (o : Reading) (q : ℚ) :
    Compares (reading r o) q (resolve r o q).order :=
  attempt_correct (resolved r o q)

theorem earlier {r : Request} {o : Reading} {q : ℚ} {i : ℕ}
    (hi : i < (resolve r o q).stage) : attempt r o q i = none := by
  have h := Nat.find_min (terminates r o q) hi
  cases he : attempt r o q i with
  | none => rfl
  | some v => exact (h (by rw [he]; rfl)).elim

def confirms (r : Request) (o : Reading) (q : ℚ) (v : Decision) : Bool :=
  (List.range v.stage).all (fun i => (attempt r o q i).isNone) &&
    decide (attempt r o q v.stage = some v.order)

theorem confirms_iff (r : Request) (o : Reading) (q : ℚ) (v : Decision) :
    confirms r o q v = true ↔ resolve r o q = v := by
  simp only [confirms,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Option.isNone_iff_eq_none,decide_eq_true_eq]
  constructor
  · rintro ⟨hl,hh⟩
    have hm : (resolve r o q).stage ≤ v.stage :=
      Nat.find_min' (terminates r o q) (by rw [hh]; rfl)
    have he := resolved r o q
    have hs : (resolve r o q).stage = v.stage := hm.eq_or_lt.resolve_right fun h =>
      by rw [hl _ h] at he; contradiction
    have ho : (resolve r o q).order = v.order := by
      rw [hs,hh] at he
      exact (Option.some.inj he).symm
    exact congrArg₂ Decision.mk hs ho
  rintro rfl
  exact ⟨fun _ hi => earlier hi,resolved r o q⟩

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.attempt_correct
#print axioms Kasumi.Impact.Port.GridBox.terminates
#print axioms Kasumi.Impact.Port.GridBox.resolved
#print axioms Kasumi.Impact.Port.GridBox.resolve_correct
#print axioms Kasumi.Impact.Port.GridBox.earlier
#print axioms Kasumi.Impact.Port.GridBox.confirms_iff
