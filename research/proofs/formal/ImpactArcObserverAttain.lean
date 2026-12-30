import ImpactArcObserverInstall

/-! Realization and exclusion use the same measured germs. Compatibility with a subset is sufficient for an actual globally smooth law, and every stable competitor must obey the scaled support tests. -/
noncomputable section
namespace Kasumi.Impact.Atlas.ArcObserver
open Coupled MeasureTheory Set Filter PhaseAffine
open scoped Topology

open Kasumi.Impact.Envelope
open Crossing (Profile)
open Curved (shock)
open Rail (Rig layers)
open Rail.Stability
open Rail.Window (MaterialConditions)
open Reinforced (Material)
open Calorimetry

variable {r : Rig} {w : ℝ} {S : Material}

variable {p : Plane} {F G : Plane → ℝ} {A V : Set Plane} {a u P T : ℝ}

variable (H : Ready F p A V a)

variable (I : Installed F p A a G) {B : Set Plane}
include H I

theorem attain (hb : B ⊆ targets p a)
    (hc : allowed F A V (scaled (germAt F p) a (central u P T)))
    (ht : ∀ i ∈ Four.probes, probeAt p a i ∈ B → Four.Tests i u P T) :
    value (germAt F p) a u ∈ Spectrum p G (A ∪ B) := by
  let b := germAt F p
  let j := scaled b a (central u P T)
  have hn : p ∉ A ∪ B := fun hy => hy.elim H.remote (fun h => unobserved p H.scale (hb h))
  have hg : Compatible cone G (A ∪ B) :=
    compatible_of_matches I.good (fun _ _ => .rfl)
  have hh : ∀ y ∈ A ∪ B, linked (germAt G y) j := by
    rintro y (hy|hy)
    · rw [germ_eq (I.keep _ (mem_insert_of_mem _ hy))]
      exact hc.2.2.2 y hy
    obtain ⟨i,hi,rfl⟩ := hb hy
    rw [I.record i hi]
    exact (scale_linked b H.scale _ _).mpr ((linked_tests i).mpr (ht i hi hy))
  have hJ : j = ⟨p,value b a u,b.d + a • (slope P T - base)⟩ := at_center b a u P T
  have hd : j.d ∈ cone := hc.2.2.1
  have hx : j.x = p := by rw [hJ]
  have hu : j.u = value b a u := by rw [hJ]
  have hl : ∀ y ∈ A ∪ B, tangent G y p < j.u ∧ j.u + j.d (y-p) < G y := by
    intro y hy
    have e := hh y hy
    simp only [linked,gap,germAt,hx,sub_pos] at e
    exact e
  obtain ⟨g,hg,he,hv,_⟩ := extra_jet cone_open cone_convex
    (H.compact.union ((finite_targets p a).subset hb).isCompact) hg hn hd hl
  exact ⟨g,fun y _ => hg y,he,hv.trans hu⟩

theorem force (hu : u ∈ Spectrum p G (targets p a)) :
    ∃ z ∈ Ioo (30 - 4/5) 30, value (germAt F p) a z = u := by
  obtain ⟨g,hg,he,rfl⟩ := hu
  let b := germAt F p
  obtain ⟨z,P,T,hJ⟩ := unscale b H.scale (germAt g p) rfl
  refine ⟨z,Four.forced (P := P) (T := T) ?_,?_⟩
  · intro i hi
    have hx : probeAt p a i ∈ targets p a := ⟨i,hi,rfl⟩
    have hs := (location H hx).2
    have hn : probeAt p a i ≠ p := fun e => unobserved p H.scale (by rwa [e] at hx)
    have hh : linked (germAt g (probeAt p a i)) (germAt g p) :=
      linked_tangent.mpr ⟨strict_support positive_convex hg hs H.origin hn,
        strict_support positive_convex hg H.origin hs hn.symm⟩
    rw [germ_eq (he _ hx),I.record i hi,←hJ] at hh
    exact (linked_tests i).mp ((scale_linked b H.scale _ _).mp hh)
  rw [at_center] at hJ
  exact congrArg Sample.u hJ

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.attain
#print axioms Kasumi.Impact.Atlas.ArcObserver.force
