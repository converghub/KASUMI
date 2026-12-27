import CaseForceCubeWindow

/-! Integer thresholds. All intervals have dimensionless units of 10⁻²⁹.
The same error budget of four units applies to every midpoint pattern. -/
namespace Kasumi.CaseForce.Cube

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

abbrev inside (c : Input Cell Edge) (s : Code) (a b : ℤ) :=
  (a+4) * denom < ticks * score c s ∧ ticks * score c s < (b-4) * denom

def positiveCode (s : Code) := decide (0 < score cube s)

def separated (s : Code) : Bool :=
  if s = awayCode then positiveCode s else
    if positiveCode s then decide (5000000004 * denom < ticks * score cube s)
    else decide (ticks * score cube s < (-5000000004) * denom)

theorem scales_checked :
    spanSq cube * ticks^2 < (4*denom)^2 ∧ spanSq lateral * ticks^2 < (4*denom)^2 := by
  decide +kernel

theorem policy_limits :
    inside cube 0 (-236668514694) (-236668514685) ∧
    inside cube awayCode 260636730 260636739 := by
  decide +kernel

theorem pair_limits :
    inside cube 20 (-5782745544) (-5782745535) ∧
    inside cube 28 59726319269 59726319278 ∧
    inside lateral 20 (-3263709900893) (-3263709900884) ∧
    inside lateral 28 (-3276551028785) (-3276551028776) := by
  decide +kernel

theorem score_tests :
    every separated = true ∧ (List.finRange 128).countP positiveCode = 44 := by
  decide +kernel

end Kasumi.CaseForce.Cube

#print axioms Kasumi.CaseForce.Cube.scales_checked
#print axioms Kasumi.CaseForce.Cube.policy_limits
#print axioms Kasumi.CaseForce.Cube.pair_limits
#print axioms Kasumi.CaseForce.Cube.score_tests
