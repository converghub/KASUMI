import ImpactArcObserverCompression

/-! The interval endpoints are tight and excluded. A supporting plane produces the upper rate bound and a mixture of at most three measurements produces the lower bound. -/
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

open Rail.Window (boundary)
open Reinforced (experiment)
variable (f : Profile) (c : Rim.Arc) (h : MaterialConditions r w S) (v : Models r)

open Envelope.Observation (moment residual_eval)
variable (P : Protocol (scene f c h v)) (s : Gauge (scene f c h v))

theorem unit_cut (e : Ends) : Covers (Envelope.corner e) (fun _ => e.R) ![1,0,0] := by
  have hle : e.L 1 - e.R 1 ≤ 0 := sub_nonpos.mpr e.entropy.le
  refine ⟨?_,?_⟩
  · intro i
    fin_cases i <;> norm_num
  simpa [Fin.sum_univ_three, Envelope.corner,fst,snd] using hle

theorem reverse_price (r : Rig) : StrictAnti (price r) := by
  intro x y hxy
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hxy _) (positive_flux r)

theorem price_interval (r : Rig) (a b : ℝ) :
    price r '' Ioo a b = Ioo (price r b) (price r a) := by
  ext q
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨reverse_price r hu.2,reverse_price r hu.1⟩
  intro hq
  let u := outletEnergy r - q / flux r
  have he : price r u = q := by
    rw [price,show u = _ from rfl,sub_sub_cancel,mul_div_cancel₀ _ (positive_flux r).ne']
  rw [←he] at hq
  exact ⟨u,⟨(reverse_price r).lt_iff_lt.mp hq.2,(reverse_price r).lt_iff_lt.mp hq.1⟩,he⟩

theorem extrema {A : Set Plane} (hc : IsCompact A) (hs : A ⊆ positive)
    (hn : hidden r ∉ A) :
    ∃ y ∈ stations r ∪ A, ∃ x : Fin 3 → Plane, (∀ i, x i ∈ stations r ∪ A) ∧
      ∃ d, Covers (hidden r) x d ∧
      rates v A = Ioo (price r (average v.F x d)) (price r (tangent v.F y (hidden r))) := by
  have hC := (finite r).isCompact.union hc
  have hS := union_subset (positive_stations r) hs
  have hF := known_stable v.stable hS
  have hN : hidden r ∉ stations r ∪ A := fun hy => hy.elim (elsewhere r) hn
  obtain ⟨y,hy,hu⟩ := lower_source (hidden r) hC ⟨_,.inl (visible r true)⟩ hF
  have hcut : (cuts (hidden r) v.F (stations r ∪ A)).Nonempty :=
    ⟨_,fun _ => (pairOf r).R,fun _ => .inl (visible r true),_,unit_cut (pairOf r),rfl⟩
  obtain ⟨⟨x,hx,d,hd,he⟩,hl⟩ := least_cut hC (compatible_cont hF) hcut
  refine ⟨y,hy,x,hx,d,hd,?_⟩
  rw [rates_eq,←price_interval]
  apply congrArg (Set.image (price r))
  ext z
  rw [spectrum_iff hC hF hS (missing r).1 hN,upper_iff]
  constructor
  · exact fun hh => ⟨hh.1 _ hy,hh.2 _ ⟨x,hx,d,hd,rfl⟩⟩
  intro hz
  refine ⟨fun x hx => (hu x hx).trans_lt hz.1,fun a ha => hz.2.trans_le ?_⟩
  exact he.le.trans (hl ha)

theorem record_bounds (hp : ¬ informative f c h v P) (hs : points f c h v P ⊆ positive) :
    ∃ y ∈ stations r ∪ points f c h v P, ∃ x : Fin 3 → Plane,
      (∀ i, x i ∈ stations r ∪ points f c h v P) ∧ ∃ d, Covers (hidden r) x d ∧
      possible f c h v P =
        Ioo (price r (average v.F x d)) (price r (tangent v.F y (hidden r))) := by
  rw [blind_possible f c h v P hp]
  exact extrema v (finite_points f c h v P).isCompact hs (fun he => hp (.inl he))

end Kasumi.Impact.Atlas.ArcObserver
#print axioms Kasumi.Impact.Atlas.ArcObserver.unit_cut
#print axioms Kasumi.Impact.Atlas.ArcObserver.reverse_price
#print axioms Kasumi.Impact.Atlas.ArcObserver.price_interval
#print axioms Kasumi.Impact.Atlas.ArcObserver.extrema
#print axioms Kasumi.Impact.Atlas.ArcObserver.record_bounds
