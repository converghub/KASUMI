import traction_extension
import traction_frame
import traction_cube

/-! Sharp initial-data tests formulated on the original body, in terms of
the weak mass and momentum equations and the energy inequality. -/
noncomputable section
namespace Kasumi.FreeBoundary.Traction
open Coupled hiding elastic
open Set MeasureTheory Filter Metric
open scoped Topology

variable {m n : Motion} {b : Body} {c T ε : ℝ} {p : Vec} {u : Vec → Vec}

theorem balance_condition (h : m.Balance b c T ε) (hT : 0 < T)
    (hc : SmoothStart m b) (hi : EqOn (m.pos 0) id b.region)
    (hu : ContDiff ℝ 1 u) (hv : EqOn (m.vel 0) u b.region)
    {H : Vec → ℝ} (hp : p ∈ b.region) (hg : Patch b H p) (hH : ContDiff ℝ 2 H)
    (w : Vec) (hw : fderiv ℝ H p w = 0) :
    contract (firstStress u p) (outer H (fun _ => w) p) = 0 := by
  obtain ⟨_,hL,_,hl,he⟩ := launch_of_balance h hT hc hi hu hv
  simpa only [contract,firstStress,he _ hp] using tangent_condition hl hL hg hH w hw

theorem face_condition (h : m.Balance threePhase c T ε) (hT : 0 < T)
    (hc : SmoothStart m threePhase) (hi : EqOn (m.pos 0) id threePhase.region)
    (hu : ContDiff ℝ 1 u) (hv : EqOn (m.vel 0) u threePhase.region)
    (x : Vec) (hx : x ∈ threePhase.region) (hy : x 1 = 0 ∨ x 1 = -1) :
    shearSpeed u x = 0 := by
  obtain ⟨_,hL,_,hl,he⟩ := launch_of_balance h hT hc hi hu hv
  simpa only [shearSpeed,he x hx] using two_faces hL hl x hx hy

theorem quadratic_forbidden {z : Vec} {α β : ℝ} (h : m.Balance threePhase c T ε)
    (hT : 0 < T) (hi : EqOn (m.pos 0) id threePhase.region)
    (hv : EqOn (m.vel 0) (quadraticLaunch z c α β) threePhase.region)
    (hne : α ≠ 0 ∨ β ≠ 0) : ¬ SmoothStart m threePhase := by
  intro hc
  have hu := (quadratic_smooth z c α β).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  obtain ⟨ha,hb⟩ := quadratic_coefficients z c α β (face_condition h hT hc hi hu hv)
  exact hne.elim (fun h' => h' ha) (fun h' => h' hb)

theorem plain (z : Vec) (c : ℝ) :
    quadraticLaunch z c 0 0 = (uniformDrift z).launch c := by
  funext x
  simp [quadraticLaunch,Drift.launch,uniformDrift,Drift.cross]

theorem occupied : threePhase.region.Nonempty := ⟨0,by simp [threePhase]⟩

theorem smooth_flight {d : Drift} (hd : ContDiff ℝ 2 d.U) (c : ℝ) (b : Body) :
    SmoothStart (d.flight c) b := by
  refine ⟨1,one_pos,fun z => (d.flight c).pos z.1 z.2,?_,fun _ _ _ _ => rfl⟩
  simp only [Drift.flight_position,Drift.launch]
  exact contDiff_snd.add (contDiff_fst.smul
    ((contDiff_snd.const_smul c).add (hd.comp contDiff_snd)))

/-- Existence on the closed interval, including the exact obstruction at
the time of compression to zero volume. -/
theorem quadratic_classification (z : Vec) (c T α β : ℝ) (hT : 0 < T) :
    (∃ m : Motion, Evolution m threePhase c T (quadraticLaunch z c α β) ∧
      SmoothStart m threePhase) ↔ α = 0 ∧ β = 0 ∧ 0 < dilation c T := by
  constructor
  · rintro ⟨m,hm,hc⟩
    have h0 := quadratic_coefficients z c α β (face_condition hm.toBalance hT hc hm.start
      ((quadratic_smooth z c α β).of_le (by norm_num)) hm.speed)
    obtain ⟨rfl,rfl⟩ := h0
    rw [plain] at hm
    exact ⟨rfl,rfl,(evolution_flow hm).horizon (uniform_quiet _ _) occupied hT.le⟩
  · rintro ⟨rfl,rfl,hp⟩
    rw [plain]
    exact ⟨_,quiet_flight (uniform_quiet z _) hp,smooth_flight (d := uniformDrift z)
      contDiff_const c _⟩

/-- Only one of the competitors has to be smooth at the start. The other
is controlled by the joint continuity of position and velocity. -/
theorem quadratic_unique {z : Vec} {α β : ℝ} (hT : 0 < T)
    (hm : Evolution m threePhase c T (quadraticLaunch z c α β))
    (hc : SmoothStart m threePhase)
    (hn : Evolution n threePhase c T (quadraticLaunch z c α β)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    EqOn (m.pos t) (n.pos t) threePhase.region ∧
      EqOn (m.vel t) (n.vel t) threePhase.region ∧
      m.F t =ᵐ[threePhase.vol] n.F t ∧ m.J t =ᵐ[threePhase.vol] n.J t := by
  obtain ⟨rfl,rfl,_⟩ := (quadratic_classification z c T α β hT).mp ⟨m,hm,hc⟩
  rw [plain] at hm hn
  exact evolution_unique (uniform_quiet _ _) occupied hm hn ht

theorem evolution_geometry {d : Drift} (h : Evolution m b c T (d.launch c))
    (hq : d.quiet b) (hb : b.region.Nonempty) {t : ℝ} (ht : t ∈ Icc 0 T)
    {S U : Set Vec} (hS : S ⊆ b.region) (hU : U ⊆ b.region) :
    InjOn (m.pos t) b.region ∧
    frontier (m.pos t '' S) ∩ frontier (m.pos t '' U) =
      m.pos t '' (frontier S ∩ frontier U) ∧
    (MeasurableSet S → volume (m.pos t '' S) = ENNReal.ofReal (dilation c t ^ 3) * volume S) :=
  (evolution_flow h).transported hq ht
    (positive_before ((evolution_flow h).horizon hq hb (ht.1.trans ht.2)) ht) hS hU

theorem shifted_classification (d : Drift) (hd : ContDiff ℝ 2 d.U)
    (hq : d.quiet threePhase) (c T α : ℝ) (hT : 0 < T) :
    (∃ m : Motion, Evolution m threePhase c T (perturbed d c α) ∧
      SmoothStart m threePhase) ↔ α = 0 ∧ 0 < dilation c T := by
  have hz : perturbed d c 0 = d.launch c := by funext x; simp [perturbed]
  constructor
  · rintro ⟨m,hm,hc⟩
    have ho : (0 : Vec) ∈ threePhase.region := by simp [threePhase]
    have hs : (0 : Vec) ∈ threePhase.solid := ⟨ho,by simp [threePhase]⟩
    have hg : spatial d.U 0 = 0 :=
      show (0 : Vec) ∈ {y | spatial d.U y = 0} from interior_subset (hq (subset_closure hs))
    have hu : ContDiff ℝ 1 (perturbed d c α) :=
      ((contDiff_id.const_smul c).add d.smooth).add
        ((Drift.cross_smooth contDiff_id).const_smul α)
    have hh := face_condition hm.toBalance hT hc hm.start hu hm.speed 0 ho (.inl rfl)
    rw [perturbed_rate] at hh
    have ha : α = 0 := by simpa [shearSpeed,hg] using hh
    subst α
    rw [hz] at hm
    exact ⟨rfl,(evolution_flow hm).horizon hq occupied hT.le⟩
  · rintro ⟨rfl,hp⟩
    rw [hz]
    exact ⟨_,quiet_flight hq hp,smooth_flight hd c _⟩

end Kasumi.FreeBoundary.Traction
end
#print axioms Kasumi.FreeBoundary.Traction.balance_condition
#print axioms Kasumi.FreeBoundary.Traction.face_condition
#print axioms Kasumi.FreeBoundary.Traction.quadratic_forbidden
#print axioms Kasumi.FreeBoundary.Traction.plain
#print axioms Kasumi.FreeBoundary.Traction.occupied
#print axioms Kasumi.FreeBoundary.Traction.smooth_flight
#print axioms Kasumi.FreeBoundary.Traction.quadratic_classification
#print axioms Kasumi.FreeBoundary.Traction.quadratic_unique
#print axioms Kasumi.FreeBoundary.Traction.evolution_geometry
#print axioms Kasumi.FreeBoundary.Traction.shifted_classification
