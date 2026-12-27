import InteractionStations

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

open BuriedFV (Components Within closeSum)
variable (P : FlowData) (Φ : Advance) {H : List ℝ} {N : ℕ} (s : Instant a)
    (T : Buried.Train a) (ξ z : ℝ) (hs : Schedule a 0 H) (hn : T.points.length=N)
    (hp : Fan.positive (resultT a P.α Φ H))
variable (i : I) {ε K : ℝ} (he : 0 ≤ ε) (ha : P.α≠0)
open BuriedFV (copies copied_sum lower_admits)

theorem expand_certificate {Y : Components} {b : ℝ}
    (h : Certificate P ξ z Φ T H Y b) (hb : b ≤ K) :
    Certificate P ξ z Φ T H Y K :=
  ⟨looser h.all hb,h.closed,h.time,h.iterate,h.signed.trans hb,
    absolute_bounds (h.signed.trans hb)⟩

include hs
theorem observed_repeat (N : ℕ) (h : Admits a p) :
    observedError P Φ (BuriedFV.replicate N h) ξ z H =
      N*volumeGain P.D P.B z P.α P.L P.hL a H.sum
        (row a P.D P.B z H.sum (resultT a P.α Φ H)) -
      (4*H.sum*(N*p)+N*(4*H.sum*(3+∑ i,P.L i))) := by
  rw [observedError,trialGain,gain_identity P _ ξ z (end_time hs),
    pressure_gain _ _ _ _ _ _ _ _ (end_time hs).1,Buried.powers,copied_sum,copies,pow_one]

include he ha
theorem film_floor {E : MovieZ → ℝ}
    (h : ∀ T : Buried.Train a, T.points.length=N → ∀ W, fullFilm P T ξ s ε W →
      |observedError P Φ T ξ z H - E W| ≤ K) :
    radiusZ a N P.α s H.sum ε ≤ K := by
  have hq := upper_valid a P.α s ε
  obtain ⟨h₁,h₂⟩ := compatible_pair P.D P.B P.α ξ s.property ha he N
  have hl := (abs_le.mp (h _ (copies N (lower_admits a)) _ ((film_fit P s _ ξ _).mpr h₁))).2
  have hu := (abs_le.mp (h _ (copies N hq) _ ((film_fit P s _ ξ _).mpr h₂))).1
  rw [observed_repeat P Φ ξ z hs] at hl hu
  unfold radiusZ fixedRadius widthU
  unfold upperZ at hu
  linarith only [hl,hu]

include hp
theorem fullFilm_minimax :
    (∃ E : MovieZ → Components, ∀ T : Buried.Train a, T.points.length=N → ∀ W,
      fullFilm P T ξ s ε W → Certificate P ξ z Φ T H (E W) K) ↔
    radiusZ a N P.α s H.sum ε ≤ K := by
  constructor
  · rintro ⟨E,hE⟩
    exact film_floor P Φ s ξ z hs he ha (E:=fun W => numerical (E W))
      (fun T hT W hw => (hE T hT W hw).signed)
  intro hk
  refine ⟨fun W => pointEstimate P Φ s z H ε (firstFrame P.D z 1 ξ a N s W),?_⟩
  intro T hT W hw
  exact expand_certificate P Φ T ξ z (film_certificate P Φ s T ξ z hs hT hp 1 he ha W hw) hk

theorem stations_minimax :
    (∃ E : (Fin N → ℝ) → Components, ∀ T : Buried.Train a, T.points.length=N → ∀ y,
      velocityFit P T ξ z i s ε y → Certificate P ξ z Φ T H (E y) K) ↔
    radiusZ a N P.α s H.sum ε ≤ K := by
  constructor
  · rintro ⟨E,hE⟩
    apply (fullFilm_minimax P Φ s ξ z hs hp he ha).mp
    exact ⟨fun W => E (firstFrame P.D z i ξ a N s W),fun T hT W hw =>
      hE T hT _ (fun _ => hw i z s (left_mem_Icc.mpr s.property.2) _)⟩
  intro hk
  exact ⟨pointEstimate P Φ s z H ε,fun T hT y hy => expand_certificate P Φ T ξ z
    (point_fixed P Φ s T ξ z hs hT hp i he ha y hy) hk⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.expand_certificate
#print axioms Kasumi.Interaction.observed_repeat
#print axioms Kasumi.Interaction.film_floor
#print axioms Kasumi.Interaction.fullFilm_minimax
#print axioms Kasumi.Interaction.stations_minimax
