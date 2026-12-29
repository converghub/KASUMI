import ImpactReinforcedRealized

/-! A finite adaptive test can start with the whole observation bank,
ask for energy and first Piola stress at arbitrary matrices, and even
obtain an entire local constitutive germ away from the zero mismatch
set. Only the path on the baseline material is used. No uniform bound
on the number of questions is required. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig)
open Crossing (Profile)

abbrev Reply := (ℝ × Mat) × Set Material

def reply (r : Rig) (S : Material) (X : Mat) : Reply :=
  (firstJet S X,{A | (discrepancy r.d.k).W X ≠ 0 ∧
    S.W =ᶠ[𝓝 X] A.W ∧ S.P =ᶠ[𝓝 X] A.P})

inductive Survey (α : Type) where
  | finish (a : α)
  | ask (X : Mat) (next : Reply → Survey α)

variable {α : Type}

def run (r : Rig) (S : Material) : Survey α → α
  | .finish a => a
  | .ask X next => run r S (next (reply r S X))

def test (r : Rig) (plan : Bank r → Survey α) (S : Material) :=
  run r S (plan (bank r S))

variable {r : Rig} {w ε : ℝ} {S : Material}

theorem reply_eq {T : Set Mat} (h : Calibrates r S T ε) {X : Mat} (hx : X ∈ T) :
    reply r S X = reply r (baseline r) X := by
  refine Prod.ext (h.measured X hx) ?_
  apply Set.ext
  intro A
  constructor
  · rintro ⟨hn,hw,hp⟩
    obtain ⟨he,hd⟩ := h.neighborhoods X hx hn
    exact ⟨hn,he.symm.trans hw,hd.symm.trans hp⟩
  rintro ⟨hn,hw,hp⟩
  obtain ⟨he,hd⟩ := h.neighborhoods X hx hn
  exact ⟨hn,he.trans hw,hd.trans hp⟩

theorem support_finite (r : Rig) (S : Material) (p : Survey α) :
    ∃ T : Set Mat, T.Finite ∧ ∀ A : Material, (∀ X ∈ T, reply r A X = reply r S X) →
      run r A p = run r S p := by
  induction p with
  | finish a => exact ⟨∅,finite_empty,fun _ _ => rfl⟩
  | ask X next ih =>
    obtain ⟨T,ht,he⟩ := ih (reply r S X)
    refine ⟨insert X T,ht.insert X,fun A hA => ?_⟩
    rw [run,run,hA X (mem_insert _ _)]
    exact he A (fun Y hY => hA Y (mem_insert_of_mem _ hY))

theorem blind (r : Rig) (plan : Bank r → Survey α) (hw : weight r < w) (hε : 0 < ε) :
    ∃ S, Twin r w S ∧ Close S (baseline r) ε ∧ bank r S = bank r (baseline r) ∧
      test r plan S = test r plan (baseline r) := by
  obtain ⟨T,ht,he⟩ := support_finite r (baseline r) (plan (bank r (baseline r)))
  obtain ⟨A,ha,hc⟩ := calibrate r hw hε ht
  refine ⟨A,ha,hc.close,bank_eq ha,?_⟩
  rw [test,test,bank_eq ha]
  exact he A (fun _ h => reply_eq hc h)

def response (r : Rig) (f : Profile) (c : Rim.Arc) (S : Material) (x : X) (i : Bool) :=
  stiffness ((select (experiment r f c S) x).phase i) x

theorem response_eq (h : Twin r w S) (f : Profile) (c : Rim.Arc)
    {x : X} (hx : x ∈ Rim.domain r c) (hy : 1 < x 2) (i : Bool) :
    response r f c S x i = 2*w*r.d.k := by
  rw [response,experiment_select f c r S x hy]
  exact twin_stiffness h hx.1 hy.le _ _

theorem blind_large (r : Rig) (plan : Bank r → Survey α) (hε : 0 < ε) (L : ℝ) :
    ∃ w S, Twin r w S ∧ Close S (baseline r) ε ∧ bank r S = bank r (baseline r) ∧
      test r plan S = test r plan (baseline r) ∧
      ∀ q, Family r q → ∀ f c, Realized q f c w S ∧
      ∀ x ∈ Rim.domain q c, 1 < x 2 → ∀ i, L < response q f c S x i := by
  let w := max (weight r) (L / (2*r.d.k)) + 1
  have hmax : max (weight r) (L / (2*r.d.k)) < w := lt_add_one _
  have hw := (le_max_left _ _).trans_lt hmax
  have hb : L < (2*r.d.k)*w := (div_lt_iff₀' (mul_pos zero_lt_two r.d.stiffness)).mp
    ((le_max_right _ _).trans_lt hmax)
  obtain ⟨A,ha,hc,he,hp⟩ := blind r plan hw hε
  refine ⟨w,A,ha,hc,he,hp,fun q hq f c => ⟨realized (same_family ha hq) f c,?_⟩⟩
  intro x hx hy i
  rw [response_eq (same_family ha hq) f c hx hy,hq.1]
  linarith only [hb]

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.reply_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.support_finite
#print axioms Kasumi.Impact.Atlas.Reinforced.blind
#print axioms Kasumi.Impact.Atlas.Reinforced.response_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.blind_large
