import FanCellDomain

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

open BuriedWeak (Test4 Event Cross Rect Wall τ ex ey ez partialAt test_cont derivative_cont
  twoD lab weak_strip across_sub across_add across_interval across_moving across_eq
  ray yAxis zAxis stream Kind times fixed shock contact movingEdge)
open EulerRay (Axis)
open StiffPhase (EOS)
local notation "rectI" => BuriedWeak.across

variable {a : Range} {p t : ℝ} (h : Admits a p)
variable (D B α c r : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I) (m : Kind)
variable (φ : Test4) (R : Rect)
variable {t₀ t₁ : ℝ} (hr : r^2=1) (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ times a)

open Buried (Train)
open BuriedWeak (Index site finish ok conservative)
variable (T : Train a) (ξ : ℝ)

open BuriedWeak (IntegralAt integral_congr_on bridge shifted reflected boundary)

def labBuild (D ξ : ℝ) : (n : ℕ) → (Fin n → AtlasAt) → AtlasAt
  | 0, _, _, _ => (outerLayer (-1),-2)
  | n+1, A, t, X =>
    if X ≤ boundary ξ D t n then labBuild D ξ n (fun k => A k.castSucc) t X
    else A (Fin.last n) t X

def sampleAt : AtlasAt :=
  labBuild D ξ T.points.length (fun k => tileSample (ok T k) D α (site ξ k.val))

def movingLine (D ξ : ℝ) (n : ℕ) := fun t => boundary ξ D t n

theorem zero_domain (f : Density2) (c : ℝ → ℝ) (u v : ℝ) : Domain c c f u v 0 := by
  refine ⟨fun _ _ _ => IntervalIntegrable.refl,?_,?_⟩
  · have hh : sliceD c c f true = fun _ => 0 := by funext t; simp [sliceD]
    rw [hh]
    exact intervalIntegrable_const
  simp [timeNet,sliceD]

include ht
theorem build_domain {n : ℕ} (A : Fin n → AtlasAt) (G : Fin n → ℝ)
    (hd : ∀ k, Domain (movingLine D ξ k.val) (movingLine D ξ (k.val+1))
      (testedSample D B L hL i m φ R (A k)) t₀ t₁ (G k)) :
    Domain (fun t => ξ+D*t) (movingLine D ξ n)
      (testedSample D B L hL i m φ R (labBuild D ξ n A)) t₀ t₁ (∑ k, G k) := by
  induction n with
  | zero =>
    rw [show movingLine D ξ 0=fun t => ξ+D*t from funext fun t => BuriedWeak.first_boundary ξ D t]
    simpa using zero_domain (testedSample D B L hL i m φ R (labBuild D ξ 0 A))
      (fun t => ξ+D*t) t₀ t₁
  | succ n ih =>
    have hh := ih (fun k => A k.castSucc) (fun k => G k.castSucc) (fun k => hd k.castSucc)
    rw [Fin.sum_univ_castSucc G]
    apply adjacent_domain ht hh (hd (Fin.last n))
    · intro t _
      unfold movingLine boundary
      linarith only [Nat.cast_nonneg (α:=ℝ) n]
    · intro t _
      change boundary ξ D t n ≤ boundary ξ D t (n+1)
      rw [BuriedWeak.next_boundary]
      linarith
    intro b t _ X
    simp only [testedSample,labBuild,movingLine]
    split <;> rfl

include hj
theorem lab_domain :
    Domain (fun t => ξ+D*t) (fun t => finish T ξ+D*t)
      (testedSample D B L hL i m φ R (sampleAt D α T ξ)) t₀ t₁
      (volumeTrain D B α L hL i m φ R T ξ t₀ t₁) := by
  apply build_domain D B L hL i m φ R ht ξ
    (fun k : Index T => tileSample (ok T k) D α (site ξ k.val))
    (fun k => bothWeak (ok T k) D B α (site ξ k.val) L hL i m φ R t₀ t₁)
  intro k
  have e₁ : movingLine D ξ k.val=fun t => site ξ k.val+D*t-2 :=
    funext fun t => (BuriedWeak.edge_left ξ D t k.val).symm
  have e₂ : movingLine D ξ (k.val+1)=fun t => site ξ k.val+D*t+2 :=
    funext fun t => (BuriedWeak.edge_right ξ D t k.val).symm
  rw [e₁,e₂]
  exact tile_domain (ok T k) D B α _ L hL i m φ R ht hj

end Kasumi.Fan
#print axioms Kasumi.Fan.zero_domain
#print axioms Kasumi.Fan.build_domain
#print axioms Kasumi.Fan.lab_domain
