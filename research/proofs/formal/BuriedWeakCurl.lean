import BuriedWeakPhysical

/-! Vorticity components are derivatives of the selected Eulerian velocity. Local equality on each open side transports the derivatives to the explicit branch formulas. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

open Filter Topology
variable (P : Setup) (T : Train a) (ξ : ℝ) (k : Index T)
    (c r : ℝ) (d : Wall) (t : ℝ) (u : Cross)

abbrev Field4 := Event → I → State V

def coord (e : Event) : V → ℝ := ![e.1.2,e.2.1,e.2.2]
def line (e : Event) (k : V) (x : ℝ) : Event :=
  ![((e.1.1,x),e.2),(e.1,(x,e.2.2)),(e.1,(e.2.1,x))] k

def slopeAt (F : Field4) (e : Event) (i : I) (k j : V) :=
  deriv (fun x => (F (line e k x) i).v j) (coord e k)

def curlAt (F : Field4) (i : I) (e : Event) : V → ℝ :=
  let d := slopeAt F e i
  ![d 1 2 - d 2 1, d 2 0 - d 0 2, d 0 1 - d 1 0]

theorem through_point (e : Event) (k : V) :
    Tendsto (line e k) (𝓝 (coord e k)) (𝓝 e) := by
  have h : Continuous (line e k) := by
    fin_cases k
    · exact (continuous_const.prodMk continuous_id).prodMk continuous_const
    · exact continuous_const.prodMk (continuous_id.prodMk continuous_const)
    exact continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have he : line e k (coord e k) = e := by fin_cases k <;> rfl
  have hp := h.tendsto (coord e k)
  rw [he] at hp
  exact hp

theorem slope_local {F G : Field4} {e : Event} (h : F =ᶠ[𝓝 e] G) (i : I) (k j : V) :
    slopeAt F e i k j = slopeAt G e i k j := by
  have hd := h.comp_tendsto (through_point e k)
  exact (hd.fun_comp (fun q => (q i).v j)).deriv_eq

theorem curl_local {F G : Field4} {e : Event} (h : F =ᶠ[𝓝 e] G) (i : I) :
    curlAt F i e = curlAt G i e := by simp only [curlAt,slope_local h]

theorem on_open_side {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsOpen S)
    {x : X} {R : X → Prop} (h : ∀ᶠ y in 𝓝[S] x, R y) :
    ∀ᶠ y in 𝓝[S] x, ∀ᶠ z in 𝓝 y, R z := by
  obtain ⟨U,hU,hx,hsub⟩ := mem_nhdsWithin.mp h
  refine mem_nhdsWithin.mpr ⟨U,hU,hx,?_⟩
  intro y hy
  exact Filter.mem_of_superset ((hU.inter hS).mem_nhds hy) hsub

theorem event_curl {σ : ℝ} (h : Presents P T ξ k r d t u σ w) (i : I) :
    curlAt (eventState P T ξ) i =ᶠ[approach P (site ξ k.val) r d t u σ]
      curlAt (lifted P (site ξ k.val) w) i := by
  have ho : IsOpen {e | 0 < σ*(radialAt P (site ξ k.val) r e-d.pos e.1.1)} :=
    isOpen_lt continuous_const (continuous_const.mul ((radius_cont P _ _).sub
      ((wall_cont d).comp continuous_fst.fst)))
  exact (on_open_side ho h).mono fun _ he => curl_local he i

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.through_point
#print axioms Kasumi.BuriedWeak.slope_local
#print axioms Kasumi.BuriedWeak.curl_local
#print axioms Kasumi.BuriedWeak.on_open_side
#print axioms Kasumi.BuriedWeak.event_curl
