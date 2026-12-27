import FanBudget
import FanTransverse

/-! Laboratory speed and incoming normal shock Mach numbers are independently prescribed. Contacts, classical equations, strict vorticity amplification, drag jump and integrated heat are properties of the same traces. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α r : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

open Buried (Material inward wave)
structure Sector (D B z α r : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (h : Admits a p)
    (t : ℝ) : Prop where
  geometry : 0 < core a p t ∧ core a p t < meet a p t ∧ meet a p t < outer t ∧ outer t < 2
  middle_eq : ∀ x, 0 ≤ r*x → Smooth D B z L hL (middle h α r) t x
  inlet_eq : ∀ x, Smooth D B z L hL (inlet h α r) t x
  buffer_eq : ∀ x, Smooth D B z L hL (buffer a p α r) t x
  ambient_eq : ∀ x, Smooth D B z L hL (outerLayer r) t x
  jump : Through (g L hL) (inward r) (wave D r p) p t
    (before (t:=t) h D B z α r) (after (t:=t) h D B z α r)
  upstream_mach : ∀ i, let q := before (t:=t) h D B z α r i
    (NormalTrace.u (inward r) q-wave D r p)^2*q.ρ/(2*q.p)=(3*p+1)/4
  spin_rise : ∀ i, let x := r*core a p t
    let u := spin D B z (inlet h α r) t x i
    0 < u ∧ u < spin D B z (middle h α r) t x i
  drag_rise : let x := r*core a p t
    let l := MovingPatch.drag (physical D B z (inlet h α r)) t x
    let q := MovingPatch.drag (physical D B z (middle h α r)) t x
    0 < l ∧ q=p*l ∧ l < q
  midline : Material (g L hL) D
    (value D B z (middle h α r) t 0) (value D B z (middle h α (-r)) t 0)
  boundary : Material (g L hL) D (value D B z (outerLayer r) t (r*2))
    (value D B z (outerLayer (-r)) t (-r*2))
  contact₁ : Material (g L hL) (D-r) (value D B z (inlet h α r) t (r*meet a p t))
      (value D B z (buffer a p α r) t (r*meet a p t))
  contact₂ : Material (g L hL) (D-r) (value D B z (buffer a p α r) t (r*outer t))
      (value D B z (outerLayer r) t (r*outer t))
  balance : internal h D B z α L hL t-internal h D B z α L hL 0 =
    work h D B z α L hL t + shock h D B z α L hL t + drag h D B z α t

include ht hr in
theorem sector (ha : α ≠ 0) : Sector D B z α r L hL h t :=
  ⟨Buried.partition h ht,core_solves h ht α r hr D B z L hL,
   inlet_solves h ht α r hr D B z L hL,buffer_solves h ht α r hr D B z L hL,
   outer_solves ht r hr D B z L hL,through h D B z α r hr L hL t,
   normal_mach h D B z α r hr t,amplify h ht D B z α r hr ha,shock_drag h ht D B z α r hr,
   center h D B z α r L hL t (-r),glue D B z r L hL t (-r),inner_contact h D B z α r L hL t,
   outer_contact ht D B z α r L hL p,exact_budget h ht D B z α L hL⟩

def speedMach (q : State V) := √((∑ k,q.v k^2)*q.ρ/(2*q.p))
def frontMach (r D p : ℝ) (q : State V) := √((NormalTrace.u (inward r) q-wave D r p)^2*q.ρ/(2*q.p))
def pressureRatio (M : ℝ) := (4*M^2-1)/3

theorem ratio_strong {M : ℝ} (hm : 1 < M) : 1 < pressureRatio M := by
  unfold pressureRatio
  nlinarith

theorem arbitrary_mach {M U : ℝ} (hm : 0 ≤ M) (hu : 1 < U) (ha : α ≠ 0) :
    ∃ a : Range, a.lo < a.hi ∧ ∃ h : Admits a (pressureRatio U),
      ∀ t ∈ Icc 0 (window a), ∀ r : ℝ, r^2=1 →
      speedMach (value (M*√2) 0 0 (outerLayer r) 0 (r*2) 1)=M ∧
      Sector (M*√2) 0 z α r L hL h t ∧
      ∀ i, frontMach r (M*√2) (pressureRatio U)
        (before (t:=t) h (M*√2) 0 z α r i)=U := by
  let a : Range := ⟨pressureRatio U,pressureRatio U+1,ratio_strong hu,by linarith⟩
  have he : Admits a (pressureRatio U) := ⟨le_rfl,a.valid⟩
  refine ⟨a,by dsimp [a];linarith,he,?_⟩
  intro t ht r hr
  refine ⟨edge_mach r M hm,sector he ht _ _ _ _ r hr L hL ha,?_⟩
  intro i
  rw [frontMach,normal_mach he _ _ _ _ _ hr]
  rw [show (3*pressureRatio U+1)/4=U^2 by unfold pressureRatio;ring,sqrt_sq (by linarith)]

end Kasumi.Fan
#print axioms Kasumi.Fan.sector
#print axioms Kasumi.Fan.ratio_strong
#print axioms Kasumi.Fan.arbitrary_mach
