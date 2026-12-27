import CaseForcePatch
import CaseForceRebase

/-! Exact checks on the archived P2 nodal field and graph. -/
namespace Kasumi.CaseForce.Patch.Snapshot
open Kasumi.CaseForce.Binary64

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev C := Drag.cylinder
abbrev D := rebase C demand route
def unitL : ℤ := 1440 * 2^192

def signedLoad (e : Fin 45) : ℤ :=
  load (tri (plus e).1) (plus e).2 -
    match minus e with
    | some ij => load (tri ij.1) ij.2
    | none => 0

def targetSrc (e : Fin 45) : Fin 41 :=
  match minus e with
  | some ij => ij.1.castSucc
  | none => 40

theorem orientation_checks : every (fun i => checked (tri i)) = true := by decide +kernel

theorem incidence_checks :
    every (fun e => decide (C.inc.dst e = (plus e).1.castSucc ∧ C.inc.src e = targetSrc e)) =
    true := by decide +kernel

theorem net_checks :
    every (fun i : Fin 40 =>
      decide (demand i.castSucc * (6 * 2^163) = -fluxScale * netFlux (tri i))) = true := by
  decide +kernel

theorem force_checks :
    every (fun e => decide (C.l e * (480 * 2^56) = unitL * signedLoad e)) = true := by
  decide +kernel

theorem residual_checks : testFlow D = true := by decide +kernel
theorem size_check : testMargin D = true := by decide +kernel

end Kasumi.CaseForce.Patch.Snapshot
#print axioms Kasumi.CaseForce.Patch.Snapshot.orientation_checks
#print axioms Kasumi.CaseForce.Patch.Snapshot.incidence_checks
#print axioms Kasumi.CaseForce.Patch.Snapshot.net_checks
#print axioms Kasumi.CaseForce.Patch.Snapshot.force_checks
#print axioms Kasumi.CaseForce.Patch.Snapshot.residual_checks
#print axioms Kasumi.CaseForce.Patch.Snapshot.size_check
