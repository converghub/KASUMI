import medium_dual
import medium_mach

/-! Replacing each probe by its ordinary mass image preserves the pairing
of force with velocity. This applies to arbitrary compact port measures. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled MeasureTheory
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : System H)

def massPort (p : Port H) : Port H :=
  {p with
    probe := fun x => gram S.L S.b (p.probe x)
    smooth := (gram S.L S.b).contDiff.comp p.smooth}

def weighted : System H :=
  {S with inlet := massPort S S.inlet, ports := fun i => massPort S (S.ports i)}

theorem weighted_cap : (weighted S).inlet.cap = S.inlet.cap := rfl

theorem weighted_probe (p : Port H) (v : H) (x : Vec) :
    ⟪(massPort S p).probe x,v⟫ = ⟪p.probe x,gram S.L S.b v⟫ :=
  (gram_inner _ _ _ _).trans (gram_flip _ _ _ _).symm

theorem weighted_mach (v : H) (x : Vec) :
    Reaction.mach ((weighted S).inlet.wind x - ⟪(weighted S).inlet.probe x,v⟫) =
    Reaction.mach (S.inlet.wind x - ⟪S.inlet.probe x,gram S.L S.b v⟫) := by
  rw [weighted,weighted_probe]
  rfl

theorem weighted_launch (M : ℝ) (v d : H) :
    weighted (launched S M (gram S.L S.b v) d) =
      launched (weighted S) M v (gram S.L S.b d) := by
  simp only [weighted,launched,massPort,pulse,gram_inner,gram_flip]

theorem weighted_load (p : Port H) (v : H) :
    (massPort S p).load v = gram S.L S.b (p.load (gram S.L S.b v)) := by
  have hc := p.smooth.continuous
  have hw : Continuous (fun x => ⟪p.probe x,gram S.L S.b v⟫) := hc.inner continuous_const
  have hp : Continuous (fun x => Reaction.push (p.wind x - ⟪p.probe x,gram S.L S.b v⟫)) :=
    Reaction.push_continuous.comp (p.regular.continuous.sub hw)
  simp only [Port.load,weighted_probe]
  rw [← (gram S.L S.b).integral_comp_comm (p.integrable (hp.smul hc))]
  simp only [massPort,map_smul]

theorem weighted_drag (p : Port H) (v : H) :
    (massPort S p).drag v = gram S.L S.b (p.drag (gram S.L S.b v)) := by
  have hc := p.smooth.continuous
  have hw : Continuous (fun x => ⟪p.probe x,gram S.L S.b v⟫) := hc.inner continuous_const
  simp only [Port.drag,weighted_probe]
  rw [← (gram S.L S.b).integral_comp_comm (p.integrable (hw.smul hc))]
  simp only [massPort,map_smul]

theorem weighted_rates (p : Port H) (v : H) :
    (massPort S p).loss v = p.loss (gram S.L S.b v) ∧
    (massPort S p).shock v = p.shock (gram S.L S.b v) ∧
    (massPort S p).rev v = p.rev (gram S.L S.b v) ∧
    (massPort S p).input v = p.input (gram S.L S.b v) := by
  simp only [Port.loss,Port.shock,Port.rev,Port.input,weighted_probe]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem weighted_changes (v : H) (z : Book) :
    changes (weighted S) v z = changes S (gram S.L S.b v) z := by
  obtain ⟨_,hs,hr,hi⟩ := weighted_rates S S.inlet v
  simp only [changes,weighted,factor,hs,hr,hi,fun p => (weighted_rates S p v).1]

theorem weighted_applied (v : H) (z : Book) :
    applied (weighted S) v z = gram S.L S.b (applied S (gram S.L S.b v) z) := by
  simp only [applied,weighted,factor,weighted_load,weighted_drag,map_sub,map_smul,map_sum]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.weighted_cap
#print axioms Kasumi.FreeBoundary.Medium.weighted_probe
#print axioms Kasumi.FreeBoundary.Medium.weighted_mach
#print axioms Kasumi.FreeBoundary.Medium.weighted_launch
#print axioms Kasumi.FreeBoundary.Medium.weighted_load
#print axioms Kasumi.FreeBoundary.Medium.weighted_drag
#print axioms Kasumi.FreeBoundary.Medium.weighted_rates
#print axioms Kasumi.FreeBoundary.Medium.weighted_changes
#print axioms Kasumi.FreeBoundary.Medium.weighted_applied
