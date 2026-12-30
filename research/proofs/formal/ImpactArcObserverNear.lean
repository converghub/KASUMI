import ImpactArcObserverScale

/-! A compact prior catalogue may be preserved in full, including all its germs. The support inequalities against this catalogue remain strict for every sufficiently small scale. -/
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

def allowed (F : Plane → ℝ) (A V : Set Plane) (j : Sample) :=
  j.x ∈ V ∧ j.x ∈ positive ∧ j.d ∈ cone ∧ ∀ y ∈ A, linked (germAt F y) j

theorem cont_scaled (b j : Sample) :
    Continuous (fun a : ℝ => (scaled b a j).x) ∧
    Continuous (fun a : ℝ => (scaled b a j).u) ∧
    Continuous (fun a : ℝ => (scaled b a j).d) := by
  simp only [scaled,position]
  exact ⟨by fun_prop, by fun_prop, by fun_prop⟩

theorem eventual_pair (hF : Envelope.Stable F) (hp : p ∈ positive) {x : Plane}
    (hx : x ∈ positive) (hne : x ≠ p) (j : Sample) :
    ∀ᶠ z : Plane × ℝ in 𝓝 (x,0),
      linked (germAt F z.1) (scaled (germAt F p) z.2 j) := by
  let b := germAt F p
  obtain ⟨hx',hu',hd'⟩ := cont_scaled b j
  have hg : linked (germAt F x) (scaled b 0 j) := by
    rw [coincide]
    exact linked_tangent.mpr ⟨strict_support positive_convex hF hx hp hne,
      strict_support positive_convex hF hp hx hne.symm⟩
  have hG := hF x hx
  have d : ContinuousAt (fderiv ℝ F) x :=
    (hG.smooth.fderiv_right (m := 0) (by norm_num)).continuousAt
  have f : ContinuousAt (fun z : Plane × ℝ => F z.1) (x,0) :=
    hG.smooth.continuousAt.comp continuousAt_fst
  have g : ContinuousAt (fun z : Plane × ℝ => fderiv ℝ F z.1) (x,0) :=
    d.comp continuousAt_fst
  have X := hx'.comp (continuous_snd (X := Plane))
  have U := hu'.comp (continuous_snd (X := Plane))
  have D := hd'.comp (continuous_snd (X := Plane))
  have ev : Continuous (fun z : Dual Plane × Plane => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have L : ContinuousAt (fun z : Plane × ℝ => gap (germAt F z.1)
      (scaled b z.2 j)) (x,0) :=
    U.continuousAt.sub (f.add (ev.continuousAt.comp
      (g.prodMk_nhds (X.continuousAt.sub continuousAt_fst))))
  have R : ContinuousAt (fun z : Plane × ℝ => gap (scaled b z.2 j)
      (germAt F z.1)) (x,0) :=
    f.sub (U.continuousAt.add (ev.continuousAt.comp
      (D.continuousAt.prodMk_nhds (continuousAt_fst.sub X.continuousAt))))
  exact (continuousAt_const.eventually_lt L hg.1).and
    (continuousAt_const.eventually_lt R hg.2)

theorem eventual_allowed (hF : Envelope.Stable F) (hp : p ∈ positive) (hn : p ∉ A)
    (hc : IsCompact A) (hs : A ⊆ positive) (hV : V ∈ 𝓝 p) (j : Sample) :
    ∀ᶠ a : ℝ in 𝓝 0, allowed F A V (scaled (germAt F p) a j) := by
  let b := germAt F p
  let W := {z : Plane × ℝ | linked (germAt F z.1) (scaled b z.2 j)}
  have ht : A ×ˢ ({0} : Set ℝ) ⊆ interior W := by
    rintro ⟨x,a⟩ ⟨hx,ha : a = 0⟩
    subst a
    exact mem_interior_iff_mem_nhds.mpr
      (eventual_pair hF hp (hs hx) (fun he => hn (he ▸ hx)) j)
  obtain ⟨U,B,_,ho,hU,hB,hW⟩ := generalized_tube_lemma hc isCompact_singleton
    isOpen_interior ht
  obtain ⟨hx,_,hd⟩ := cont_scaled b j
  have hx' : Tendsto (fun a => (scaled b a j).x) (𝓝 0) (𝓝 p) := by
    simpa only [ContinuousAt,coincide] using hx.continuousAt (x := 0)
  have hd' : Tendsto (fun a => (scaled b a j).d) (𝓝 0) (𝓝 b.d) := by
    simpa only [ContinuousAt,coincide] using hd.continuousAt (x := 0)
  filter_upwards [hx'.eventually (eventually_mem_set.mpr hV),
    hx'.eventually (positive_open.mem_nhds hp),
    hd'.eventually (cone_open.mem_nhds (hF p hp).gradient),
    ho.mem_nhds (hB (mem_singleton 0))] with a ha hb hd hBa
  exact ⟨ha,hb,hd,fun y hy =>
    (show (y,a) ∈ W from interior_subset (hW (a := (y,a)) ⟨hU hy,hBa⟩))⟩

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.cont_scaled
#print axioms Kasumi.Impact.Atlas.ArcObserver.eventual_pair
#print axioms Kasumi.Impact.Atlas.ArcObserver.eventual_allowed
