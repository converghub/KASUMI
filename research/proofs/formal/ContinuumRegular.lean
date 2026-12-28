import ContinuumWeak
import ContinuumVortex

noncomputable section
namespace Kasumi.Continuum
open Finset EulerRay NormalTrace PhaseAffine SlipClock

structure RegularAt (u : Event → Q) (z : Event) (i : D) : Prop where
  density : ContinuousAt (fun y => (u y i).ρ) z
  pressure : ContinuousAt (fun y => (u y i).p) z
  vel : ∀ a, ContinuousAt (fun y => (u y i).v a) z

structure RegularRate (r : Event → Rates D) (z : Event) : Prop where
  mass : ContinuousAt (fun y => (r y).dm) z
  mom : ∀ a, ContinuousAt (fun y => (r y).dp a) z
  energy : ContinuousAt (fun y => (r y).dE) z
  vel : ∀ a, ContinuousAt (fun y => (r y).dv a) z

variable {z : Event} {u : Event → Q} {i : D} {r : Event → Rates D}

theorem current_cont (hu : RegularAt u z i) (g : Medium) (b : Slot) (m : Component) :
    ContinuousAt (fun y => current g i b (u y) m) z := by
  obtain ⟨hρ,hp,hv⟩ := hu
  have hr := (u z i).density.ne'
  have he := (u z i).pressure.ne'
  cases m <;> simp only [current,mass,mom,total,NormalTrace.j,NormalTrace.u,
    FrontHeat.p,FrontHeat.E,FrontHeat.U,ContinuumEntropy.current,ContinuumEntropy.entropy] <;>
    fun_prop (disch:=assumption)

theorem change_cont (hu : RegularAt u z i) (ha : RegularRate r z)
    (g : Medium) (b : Slot) (m : Component) :
    ContinuousAt (fun y => change g i b (u y) (r y) m) z := by
  obtain ⟨hρ,hp,hv⟩ := hu
  obtain ⟨hm,hj,hE,hd⟩ := ha
  have hr := (u z i).density.ne'
  have he := (u z i).pressure.ne'
  have ht : ContinuousAt (fun y => temp g (u y) i) z :=
    (hp.div (hρ.const_mul _) (mul_pos (sub_pos.mpr (g i).exponent) (u z i).density).ne').div_const _
  have htn := (ContinuumEntropy.temperature_pos g (u z) i).ne'
  cases m <;> simp only [change,ContinuumEntropy.entropy,value,dot,FrontHeat.p,
    FrontHeat.U,kinetic] <;> fun_prop (disch:=assumption)

variable {K : Closure} {w : ℝ → ℝ}

theorem temporal_cont (hm : Mode K w) (ht : 0 ≤ z.1) (i : D) :
    ContinuousAt (fun y : Event => keep (thermal (d y.1) (w y.1) i)) z :=
  (keep_rate (temperature_rate hm ht i)
    (thermal_pos (d_pos _) (d_le _ ht) (hm.positive _ ht) (hm.bounded _ ht) i)).continuousAt.comp
    continuousAt_fst

theorem regular (g : Medium) (M : ℝ) (hm : Mode K w) (ht : 0 ≤ z.1) (i : D) :
    RegularAt (fun y => solution g M w y.1 y.2) z i := by
  have hw : ContinuousAt (fun y : Event => w y.1) z :=
    (hm.rate _ ht).continuousAt.comp continuousAt_fst
  have hB := (vortex_cont (M*sound g-1)).comp (continuous_snd (X:=ℝ))
  refine ⟨continuousAt_const,(temporal_cont hm ht i).const_mul _,fun a => ?_⟩
  exact (hB.continuousAt.add (hw.const_mul (side i))).const_mul (direction a)

def derivatives (g : Medium) (M : ℝ) (K : Closure) (w : ℝ → ℝ) (y : Event) :=
  jet g direction (vortex (M*sound g-1) y.2) (gradient y.2) (d y.1) (w y.1) (K (d y.1) (w y.1))

theorem rates_cont (g : Medium) (M : ℝ) (hm : Mode K w)
    (hk : Continuous (fun p : ℝ × ℝ => K p.1 p.2)) (ht : 0 ≤ z.1) (i : D) (b : Slot) :
    RegularRate (fun y => derivatives g M K w y b i) z := by
  have hw : ContinuousAt (fun y : Event => w y.1) z :=
    (hm.rate _ ht).continuousAt.comp continuousAt_fst
  have hd : ContinuousAt (fun y : Event => d y.1) z :=
    (d_rate _).continuousAt.comp continuousAt_fst
  have hc : ContinuousAt (fun y : Event => K (d y.1) (w y.1)) z :=
    hk.continuousAt.comp (hd.prodMk_nhds hw)
  have hB : ContinuousAt (fun y : Event => vortex (M*sound g-1) y.2) z :=
    (vortex_cont _).continuousAt.comp continuousAt_snd
  have hG (a : D) : ContinuousAt (fun y : Event => gradient y.2 a) z :=
    (gradient_cont a).continuousAt.comp continuousAt_snd
  have hT := temporal_cont hm ht i
  have hS := hB.add (hw.const_mul (side i))
  cases b with
  | none =>
    have hv := (hc.neg.mul hw).const_mul (side i)
    have du := (hc.mul (hw.pow 2)).sub (hd.const_mul (offset i))
    exact ⟨continuousAt_const,fun a => (hv.const_mul (direction a)).const_mul (massOf i),
      (du.add (hS.mul hv)).const_mul (massOf i),fun a => hv.const_mul (direction a)⟩
  | some a =>
    have hj := (hG a).const_mul (direction a)
    have hE := (((hT.const_mul (massOf i)).add (continuousAt_const (y:=(g i).pInf))).add
      (continuousAt_const (y:=massOf i*(g i).q))).add
        (((hS.pow 2).const_mul (massOf i)).div_const 2)
    have hp := (hT.const_mul (((g i).γ-1)*massOf i)).sub
      (continuousAt_const (y:=(g i).pInf))
    exact ⟨hj.const_mul (massOf i),fun k => (hS.const_mul (2*massOf i*direction k)).mul hj,
      ((hE.add hp).add ((hS.pow 2).const_mul (massOf i))).mul hj,
      fun k => (hG a).const_mul (direction k)⟩

theorem distributional {g : Medium} (hc : ∀ i, (g i).cv = 1) (M : ℝ) (hm : Mode K w)
    (hk : Continuous (fun p : ℝ × ℝ => K p.1 p.2)) :
    Weak g K (solution g M w) :=
  weak_of_balance (R:=derivatives g M K w)
    (fun z hz => pointwise hc (shear _) hm hz.le z.2)
    (fun i b m _ hz => current_cont (regular g M hm hz.le i) g b m)
    (fun i b m _ hz => change_cont (regular g M hm hz.le i) (rates_cont g M hm hk hz.le i b) g b m)

end Kasumi.Continuum
#print axioms Kasumi.Continuum.current_cont
#print axioms Kasumi.Continuum.change_cont
#print axioms Kasumi.Continuum.temporal_cont
#print axioms Kasumi.Continuum.regular
#print axioms Kasumi.Continuum.rates_cont
#print axioms Kasumi.Continuum.distributional
