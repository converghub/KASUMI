import ImpactReinforcedControl

/-! The observations include each complete branch continuation, the
trace of stored energy and first Piola stress on every realized
deformation, and the actual values of each surface load, including the
graph tie convention. The free constitutive maps away from these
deformations are not recorded. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

variable {I : Type}

structure BranchData (I : Type) where
  fields : Flow.State I
  energy : I → Scalar
  piola : I → X → Mat
  stress : I → X → Mat

def branch (m : Flow.State I) : BranchData I where
  fields := { m with phase := fun i => { m.phase i with W := 0, P := 0 } }
  energy := fun i z => (m.phase i).W ((m.phase i).F z)
  piola := fun i z => (m.phase i).P ((m.phase i).F z)
  stress := fun i => Coupled.stress (m.phase i)

inductive History (I : Type) where
  | region (m : BranchData I)
  | split (g : Graph) (load : Vec → I → Flow.Rates) (l r : History I)

def history (J : Flow.Loads I) : Flow.Mesh I → History I
  | .leaf m => .region (branch m)
  | .split g l r => .split g (J ∘ meet g l r) (history J l) (history J r)

variable {p : Flow.Mesh I} {J J' : Flow.Loads I} {S : Material}

theorem branch_eq {m : Flow.State I} (h : Fits S m) :
    branch (state S m) = branch m := by
  have he (i : I) (z : X) : ((state S m).phase i).W (((state S m).phase i).F z) =
      (m.phase i).W ((m.phase i).F z) := (values (h i) z).1
  have hp (i : I) (z : X) : ((state S m).phase i).P (((state S m).phase i).F z) =
      (m.phase i).P ((m.phase i).F z) := (values (h i) z).2
  have hs (i : I) : stress ((state S m).phase i) = stress (m.phase i) := stress_eq (h i)
  simp only [branch,he,hp,hs]
  rfl

theorem history_eq (hp : Every (Fits S) p) (hj : Preserves S J J') :
    history J' (mesh S p) = history J p := by
  induction p with
  | leaf m => rw [mesh,history,history,branch_eq hp]
  | split g l r hl hr =>
    rw [Every] at hp
    have he : J' ∘ meet g (mesh S l) (mesh S r) = J ∘ meet g l r := by
      funext y
      rw [Function.comp_apply,meet_mesh,hj]
      rfl
    rw [mesh,history,history,hl hp.1,hr hp.2,he]

open Control

structure Measurements (I : Type) where
  data : History I
  currents : I → Flow.Qty → Current
  account : I → Flow.Qty → Source
  residual : I → Flow.Qty → Source
  bound : I → Flow.Qty → Source
  net : List Wall → I → Flow.Qty → Source
  thermal : Source
  pressure : Source
  heat : Scalar → Fin 5 → ℝ
  budget : Source
  ledger : List Wall → ℝ → ℝ → Balance.Ledger

variable [Fintype I]

def measure (p : Flow.Mesh I) (J : Flow.Loads I) : Measurements I where
  data := history J p
  currents := fun i q => readout p (Flow.flux i q)
  account := fun i q => account (Flow.source i q) (Flow.rhs J i q) p
  residual := Flow.residual p J
  bound := Flow.bound p J
  net := fun ws i q => net p (Flow.flux i q) ws
  thermal := Flow.observed p
  pressure := Flow.work p J
  heat := Flow.heats p J
  budget := Flow.budget p J
  ledger := ledger p J

theorem measure_eq (hp : Every (Fits S) p) (hj : Preserves S J J') :
    measure (mesh S p) J' = measure p J := by
  have hr : Flow.residual (mesh S p) J' = Flow.residual p J :=
    funext fun i => funext fun q => residuals hp hj i q
  have hb : Flow.bound (mesh S p) J' = Flow.bound p J :=
    funext fun i => funext fun q => bounds hp hj i q
  have hl : ledger (mesh S p) J' = ledger p J :=
    funext fun a => funext fun b => funext fun c => ledger_eq hp hj a b c
  simp only [measure,history_eq hp hj,fluxes hp,accounts hp hj,hr,hb,phase_net hp,observed hp,
    work hp hj,heats hp hj,budget hp hj,hl]

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.branch_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.history_eq
#print axioms Kasumi.Impact.Atlas.Reinforced.measure_eq
