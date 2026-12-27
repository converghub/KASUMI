import FanSeparation

/-! Two scalar readings suffice for exact recovery. Every continuous single reading, even with an arbitrary decoder and without noise, has a quantitative positive worst-case error for at least two tiles. -/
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
open intervalIntegral
open Buried (Gauge Train testSum measured transform)

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

variable {x y δ c d : ℝ} {n : ℕ}

variable {H : List ℝ} {q r : Cell}

variable (T : Train a) (σ : Policy)

open BuriedFV (Components Within closeSum)
variable {N n : ℕ} {K ε u : ℝ} (hs : Schedule a 0 H)

variable (hu : u ∈ Icc (0:ℝ) (window a)) (ha : α ≠ 0)

open BuriedFV (copies copied_sum lower_admits upper_admits)


def scalarTest (a : Range) (N : ℕ) (E : Train a → ℝ) :=
  continuousScalar (BuriedFV.replicate (N-2*(N/2)) (lower_admits a)) (N/2) E

include hs
theorem one_lower (h : a.lo < a.hi) {E : Train a → ℝ} {A : ℝ → Components}
    (he : continuousScalar T n E)
    (err : ∀ U : Train a, U.points.length=n+n+T.points.length →
      Within K (actual D B z α L hL U σ H) (A (E U))) :
    singleFloor a n H.sum ≤ K := by
  obtain ⟨F,hf,hE⟩ := he
  obtain ⟨v,w,hv,hw,hvw,hΔ⟩ := repeated_value h hf
  have hv₁ : Admits a v.1 := (contained hv).1
  have hv₂ : Admits a v.2 := (contained hv).2
  have hw₁ : Admits a w.1 := (contained hw).1
  have hw₂ : Admits a w.2 := (contained hw).2
  have hU := err _ (twin_length T hv₁ hv₂ n)
  have hV := err _ (twin_length T hw₁ hw₂ n)
  rw [hE _ _ hv₁ hv₂,Prod.mk.eta,hvw] at hU
  rw [hE _ _ hw₁ hw₂,Prod.mk.eta] at hV
  have hK := (abs_nonneg _).trans hU.shock
  apply scalar_floor hv hw (end_time hs).1 hK hΔ
  · have h₁ := (abs_le.mp hU.shock).2
    have h₂ := (abs_le.mp hV.shock).1
    simp only [actual,twin_shock D B z α L hL T _ _ n (end_time hs)] at h₁ h₂
    unfold shockShift
    linarith only [h₁,h₂]
  have h₁ := (abs_le.mp hU.space).2
  have h₂ := (abs_le.mp hV.space).1
  simp only [actual,twin_space D B z α L hL T _ _ n (end_time hs).1] at h₁ h₂
  unfold shift
  linarith only [h₁,h₂]

theorem two_necessary (h : a.lo < a.hi) (hn : 2 ≤ N) (ht : 0 < H.sum)
    {E : Train a → ℝ} {A : ℝ → Components} (he : scalarTest a N E)
    (err : ∀ U : Train a, U.points.length=N →
      Within K (actual D B z α L hL U σ H) (A (E U))) :
    0 < singleFloor a (N/2) H.sum ∧ singleFloor a (N/2) H.sum ≤ K := by
  refine ⟨single_positive h (by omega) ht,one_lower D B z α L hL _ σ hs h (A:=A) he ?_⟩
  intro U hU
  apply err
  rw [copies] at hU
  omega

include ha hu
theorem minimum_channels (h : a.lo < a.hi) (hn : 2 ≤ N) (ht : 0 < H.sum) :
    scalarTest a N (fun U => (signals D B z α U u).1) ∧
    scalarTest a N (fun U => (signals D B z α U u).2) ∧
    (∀ T : Train a, T.points.length=N →
      estimate a α L σ H N u (signals D B z α T u)=actual D B z α L hL T σ H) ∧
    0 < singleFloor a (N/2) H.sum ∧
    ∀ (E : Train a → ℝ) (A : ℝ → Components) (K : ℝ), scalarTest a N E →
      (∀ T : Train a, T.points.length=N →
        Within K (actual D B z α L hL T σ H) (A (E T))) →
      singleFloor a (N/2) H.sum ≤ K := by
  obtain ⟨h₁,h₂⟩ := continuous_pair D B z α
    (BuriedFV.replicate (N-2*(N/2)) (lower_admits a)) hu ha (N/2)
  refine ⟨h₁,h₂,?_,single_positive h (by omega) ht,?_⟩
  · rintro T rfl
    exact sensor_recovers D B z α L hL T σ hs hu ha
  exact fun _ _ _ he err => (two_necessary D B z α L hL σ hs h hn ht he err).2

end Kasumi.Fan
#print axioms Kasumi.Fan.one_lower
#print axioms Kasumi.Fan.two_necessary
#print axioms Kasumi.Fan.minimum_channels
