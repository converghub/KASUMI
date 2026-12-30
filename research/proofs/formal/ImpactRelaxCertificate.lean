import ImpactRelaxRun

/-! The generic eight-coordinate certificate on an explicit dynamics,
time grid, stopped path, domain and constants. Its spatial entry retains
the model discrepancy described in ImpactRelaxErrors. -/
noncomputable section
namespace Kasumi.Impact.Relax
open Coupled CompareFV FaceHeat FVTube

variable (d : Film.Setup) {S : Stack} (p : Window S) {N : ℕ}

def Fine (N : ℕ) :=
  2 * width (initial d p) * initial d p * Film.elapsed p ≤ (N : ℝ)

theorem fine_exists : ∃ n : ℕ, ∀ N ≥ n, Fine d p N := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * width (initial d p) * initial d p * Film.elapsed p)
  exact ⟨n,fun _ h => hn.le.trans (Nat.cast_le.mpr h)⟩

theorem fine_positive (hf : Fine d p N) : 0 < N := by
  have hu := initial_pos d p
  have hp := width_pos (initial d p)
  have ht := Film.elapsed_pos p
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hf)

theorem fine_bound (hf : Fine d p N) :
    2 * width (initial d p) * initial d p * step p N ≤ 1 := by
  rw [step,←mul_div_assoc,div_le_one (Nat.cast_pos.mpr (fine_positive d p hf))]
  exact hf

theorem run_controlled (hf : Fine d p N) : Controlled (step p N) (run d p N) N :=
  controlled_fraction (initial_pos d p) (step_pos p (fine_positive d p hf)) (fine_bound d p hf) N

theorem run_checked (hf : Fine d p N) :
    Checked gas scheme (ticks p N) N (track (initial d p) (run d p N)) (plan (initial d p)) :=
  checked _ _ (step_pos p (fine_positive d p hf)) (run_controlled d p hf)

theorem nonvacuous :
    ∃ n : ℕ, ∀ N ≥ n,
      let u := initial d p
      let z := run d p N
      0 < N ∧
      Trial gas scheme (curve u p.start) (ticks p N) (track u (be u (step p N)))
        (track u z) N p.start p.finish ∧
      Checked gas scheme (ticks p N) N (track u z) (plan u) ∧
      ∀ i < N, 0 < observed (step p N) z i := by
  obtain ⟨n,h⟩ := fine_exists d p
  refine ⟨n,fun N hN => ?_⟩
  have hf := h N hN
  have hn := fine_positive d p hf
  exact ⟨hn,film_trial d p hn (run_path d p hn),run_checked d p hf,
    fun i _ => (run_residual d p hn i).1⟩

theorem certificate (ho : S.Oriented) (hf : Fine d p N) :
    let u := initial d p
    let z := run d p N
    let x := split d p N z
    let y := Solution.prediction d p (increment (track u z) N)
    let D := data u p.start (step p N) N z
    let r := semiError (ticks p N) N D
    let s := beError scheme (ticks p N) N D
    (∀ i, |x i-y i| ≤ Solution.radii r s i) ∧
    (∀ c : Fin 8 → ℝ, |∑ i, c i * (x i-y i)| ≤ Film.margin r s (c 5) (c 6) (c 7)) ∧
    (∑ i, y i) = Balance.reading (track u z) N (Solution.ledger d p) := by
  have hn := fine_positive d p hf
  exact Solution.certificate d p ho (film_trial d p hn (run_path d p hn))
    (run_checked d p hf) (fun _ _ => ⟨_,rfl⟩) (fun _ _ => ⟨_,rfl⟩)

end Kasumi.Impact.Relax
#print axioms Kasumi.Impact.Relax.fine_exists
#print axioms Kasumi.Impact.Relax.fine_positive
#print axioms Kasumi.Impact.Relax.fine_bound
#print axioms Kasumi.Impact.Relax.run_controlled
#print axioms Kasumi.Impact.Relax.run_checked
#print axioms Kasumi.Impact.Relax.nonvacuous
#print axioms Kasumi.Impact.Relax.certificate
