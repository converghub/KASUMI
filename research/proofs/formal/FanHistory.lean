import FanTrain

/-! History records every probe in the model, the rescaled pressure powers through the specified order, and even the true cumulative friction heat. Each signal is available at every transverse position and physical time in the window. -/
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
open Buried (Matches)
variable {a : Range} {t : ℝ} {S T : Train a} {n N : ℕ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

abbrev Instant (a : Range) := Set.Icc (0:ℝ) (window a)
structure History (a : Range) (n : ℕ) where
  count : ℕ
  probes : ℝ → Instant a → I → Probe → ℝ
  powers : ℝ → Instant a → I → Fin (n+1) → ℝ
  drag : ℝ → Instant a → ℝ

def history (T : Train a) (n : ℕ) : History a n where
  count := T.points.length
  probes := fun y s i v => read D B y α T s (probe v i)
  powers := fun y s i m => read D B y α T s (pressureGauge s i (·^(m:ℕ)))
  drag := fun y s => readDrag D B y α T s

theorem scan_phase (i : I) (k : ℕ) (ht : 0 ≤ t) :
    read D B z α T t (pressureGauge t i (·^k))=j i^k*scan D B z α T t k := by
  rw [scan_same _ _ _ _ _ _ ht,←Buried.scaling D (fun _ => z) 0 α i t T k]
  unfold read Buried.read
  congr 1
  funext p h
  exact pressure_cell h D B z α i _ ht

theorem equal_drag (hm : Matches n S T) (hn : 1 ≤ n) (ht : t ∈ Icc 0 (window a)) :
    readDrag D B z α S t = readDrag D B z α T t := by
  rw [drag_sum _ _ _ _ _ _ ht,drag_sum _ _ _ _ _ _ ht,hm _ hn,Buried.match_length hm]

theorem equal_gains (hm : Matches n S T) (hn : 1 ≤ n) (ht : 0 ≤ t) :
    gain D B z α L hL S t = gain D B z α L hL T t := by
  rw [pressure_gain _ _ _ _ _ _ _ _ ht,pressure_gain _ _ _ _ _ _ _ _ ht,
    hm _ hn,Buried.match_length hm]

theorem equal_history (hm : Matches n S T) (hn : 1 ≤ n) :
    history D B α S n=history D B α T n := by
  unfold history
  congr 1
  · exact Buried.match_length hm
  · funext y s i v
    exact read_matches D B y α v i hm hn s.property
  · funext y s i k
    rw [scan_phase _ _ _ _ _ _ s.property.1,scan_phase _ _ _ _ _ _ s.property.1,
      scan_same _ _ _ _ _ _ s.property.1,scan_same _ _ _ _ _ _ s.property.1,
      Buried.match_scan _ _ _ _ _ hm _ (Nat.le_of_lt_succ k.isLt)]
  funext y s
  exact equal_drag D B y α hm hn s.property

theorem observation_iff (hn : 1 ≤ n) :
    history D B α S n=history D B α T n ↔ Matches n S T := by
  refine ⟨fun h m hm => ?_,fun e => equal_history D B α e hn⟩
  rw [←Buried.decoded D (fun _ => 0) 0 α S 0 m le_rfl,
    ←Buried.decoded D (fun _ => 0) 0 α T 0 m le_rfl]
  apply Buried.decode_depends
  intro k hk
  let zero : Instant a := ⟨0,le_rfl,(window_pos a).le⟩
  rw [←scan_same D B 0 α S k le_rfl,←scan_same D B 0 α T k le_rfl]
  exact congrArg (fun H => H.powers 0 zero 0 ⟨k,Nat.lt_succ_of_le (hk.trans hm)⟩) h

end Kasumi.Fan
#print axioms Kasumi.Fan.scan_phase
#print axioms Kasumi.Fan.equal_drag
#print axioms Kasumi.Fan.equal_gains
#print axioms Kasumi.Fan.equal_history
#print axioms Kasumi.Fan.observation_iff
