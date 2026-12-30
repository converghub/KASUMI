import ImpactLensExactFinite
import ImpactLensExactCommon
import ImpactCylinderRim

/-! Nonempty physical instances at every prescribed positive duration. The material drive is selected before the run. Incoming laboratory Mach can be zero, while the relative incident normal Mach is strictly supersonic. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder.LensExact
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)

variable {t : Template} (h : legal t)
variable {r : Rig} (f : Profile) {c : Arc} (v : Vec)
variable {p T a b ε : ℝ} (hp : 0 < p) {N : ℕ} {w : ℕ → ℝ}

theorem long_drive (hT : 0 < T) (F : Fluid) : ∃ d : Rail.Drive, T < Rail.solidTime d F := by
  let z := min (Rail.minStretch F^2) (F.P*F.ρ⁻¹)
  have h₁ := (Rail.stretch_range F).1
  have hp := F.P_pos
  have hr := F.density
  have hz : 0 < z := lt_min (by positivity) (by positivity)
  let α := z/(10*(T+1))
  have ha : 0 < α := by unfold α; positivity
  have he : (T+1)*(10*α) = z := by unfold α; field_simp; ring
  have hu : T*(10*α) < z := (mul_lt_mul_of_pos_right
    (lt_add_one T) (by positivity : 0 < 10*α)).trans_eq he
  let d : Rail.Drive := ⟨α,T+1,1,1,1,1/2,ha,by positivity,one_pos,one_pos,one_pos,
    by norm_num,by norm_num⟩
  refine ⟨d,?_⟩
  change T < min ((T+1)/1) (min (Rail.minStretch F^2/(10*α)) (F.P*F.ρ⁻¹/(10*1*α)))
  rw [div_one,mul_one,lt_min_iff,lt_min_iff,lt_div_iff₀ (by positivity),lt_div_iff₀ (by positivity)]
  exact ⟨lt_add_one _,hu.trans_le (min_le_left _ _),hu.trans_le (min_le_right _ _)⟩

def separated (h : legal t) (hp : 0 < p) (r : Rig) (f : Profile) (c : Arc) (v : Vec)
    (T a b : ℝ) : Prop :=
  let m := report r f c v T a b
  Balance.Closed m ∧ 0 < m.front ∧ 0 < m.drag ∧ 0 < m.fluid ∧ 0 < m.solid ∧ 0 < m.slip ∧
  ∀ n w, 0 < n → Relax.Admissible 1 w n →
    let y := readings h hp r f c v T a b
    let x := recover t p T n (w n) y
    let u := amplitude r a b
    x = solveBook r f c v T a b n w ∧
    (∑ i, x i) = Balance.reading (Relax.track u (scaledPath u w)) n m

theorem closed_recovery (hr : InteriorRun r c T) (hb : Band c a b) :
    separated h hp r f c v T a b := by
  have ht := hr.duration.le.trans (min_le_left _ _)
  obtain ⟨_,_,hc,h₀,h₁,h₂,h₃,h₄⟩ := band_balance (r:=r) f v hb hr.start ht
  refine ⟨hc,h₀,h₁,h₂,h₃,h₄,fun n w hn hw => ?_⟩
  have he := exact_eight h f v hp hr.fixed hb hr.start ht hn hw
  exact ⟨he,by rw [he]; exact (solver_book f v hr.fixed hb hr.start ht hn hw).1⟩

variable {M L γ ρ A : ℝ}

def witnessed (r : Rig) (f : Profile) (c : Arc) (v : Vec) (T M L ω : ℝ) : Prop :=
  InteriorRun r c T ∧ Motion r f c v ∧ positivePressure (flight r f c v) ∧
  (∀ i t z, Cylinder.readings r f c v i t z M L ω) ∧
  flux r f c v T (-(c.R/2)) (c.R/2) .energy = 4*T*c.σ*M ∧
  ∀ a b, ∀ hb : Band c a b,
    optimal broad_legal (by norm_num : (0:ℝ) < 3) r f v T hb (5/3) ∧
    (∀ t, ∀ j : legal t, ∀ p, ∀ hp : 0 < p, separated j hp r f c v T a b) ∧
    ∀ p, ∀ hp : 0 < p, (∃ i, ∃ j : legal (trial i), common j hp r f v T hb) ↔
      2/contrast-2 < aperture p (worst T)

theorem arbitrary_mach (g : StiffPhase.EOS) (hρ : 0 < ρ) (hγ : 1 < γ) (hA : 0 < A)
    (hM : 0 ≤ M) (hL : 1 < L) (ω : ℝ) (hT : 0 < T) :
    ∃ (d : Rail.Drive) (c : Arc) (v : Vec) (f : Profile),
      let R := Rail.build d ⟨γ,L,hγ,hL⟩ 0 g hρ
      c.R = A ∧ c.σ = A*(1/γ/2) ∧ v 1 = M ∧ v 2 = 0 ∧ witnessed R f c v T M L ω := by
  have hγ' := zero_lt_one.trans hγ
  let c : Arc := ⟨A,A*(1/γ/2),hA,by positivity⟩
  let P : Crossing.Params := ⟨γ,L,hγ,hL⟩
  obtain ⟨d,hd⟩ := long_drive hT (Rail.fill P g hρ)
  let R := Rail.build d P 0 g hρ
  have hg : Rim.gap c < 1/γ := by
    change A*(1/γ/2)/A < 1/γ
    rw [mul_div_cancel_left₀ _ hA.ne']
    exact half_lt_self (by positivity)
  have hr : InteriorRun R c T := ⟨rfl,hT,hd,le_rfl,hg⟩
  obtain ⟨_,v,f,_,hy,hz,_,_,he,hm,_⟩ :=
    (all_mach c d g hρ hγ hM hL M 0 ω ∅ one_pos).mpr (fun h => ⟨h,rfl⟩)
  have hh := (full_transfer f v c hT (hr.duration.le.trans (min_le_left _ _))).2.2.2.2
  rw [hy] at hh
  exact ⟨d,c,v,f,rfl,rfl,hy,hz,hr,hm,hm.pressure.mpr hg,he,hh,fun _ _ hb =>
    ⟨broad_optimal f v hr hb,fun _ j _ hp => closed_recovery j f v hp hr hb,
      fun _ hp => common_iff f v hp hr hb⟩⟩

end Kasumi.Impact.Atlas.Cylinder.LensExact
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.long_drive
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.closed_recovery
#print axioms Kasumi.Impact.Atlas.Cylinder.LensExact.arbitrary_mach
