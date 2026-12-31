import ImpactBoundaryIdentify
import ImpactBoundaryMinimax
import ImpactBoundarySensitivity

/-! Entry point for the caloric boundary and work identities.

* `measured` keeps both physical time sections and every exterior face.
* `certificate` identifies all nine entries of the analytic ledger.
* `discretize` connects the five heat sources and the three signed
  errors to the scalar evaluator in real arithmetic.
* `exterior_vectors` gives the entire set left by exterior observations.
  With a seam reading, `recover_channels` is an explicit inverse.
* `sensor_certificate` is the sharp error of its affine extension
  under independent additive noise in the four reported numbers.

The matched and two signed branches are selected independently at
the gas and liquid reflections. No test with vanishing exterior values
and no sign choice for either computed pressure jump is required. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Film Set

variable (d : Setup) {S : Stack} (w : Window S)

theorem certificate (h : S.Oriented) :
    let q := scalarLedger d w (drift d w.start) (baseline d w)
    Solution.ledger d w = q ∧
    Coarse.stored d w w.start = q.first ∧ Coarse.stored d w w.finish = q.last ∧
    fluxTotal d w ones = q.exterior ∧ actualWork d w ones = q.work ∧
    q.last - q.first = storageTotal d w ∧
    Solution.heating d w ones = Balance.heats q ∧
    storageTotal d w + q.exterior - q.work = ∑ j, Balance.heats q j ∧
    (∀ j, 0 < Balance.heats q j) := by
  dsimp only
  rw [←ledger_matches d w h]
  refine ⟨rfl,Coarse.start_storage d w h,Coarse.finish_storage d w h,?_,?_,
    ledger_storage d w h,Solution.totals d w h,?_,Solution.strictly_positive d w h⟩
  · rw [actual_exterior d w h,ledger_exterior d w h]
  · rw [ledger_actual d w h]
  rw [ledger_exterior d w h,ledger_work d w h,field_closure d w h,Solution.totals d w h]

/-- The closure equation by itself leaves a common shift of the
exterior flux and work. The separate face and work integrals fix it. -/
theorem balance_shift (h : S.Oriented) (x y : ℝ) :
    storageTotal d w + x - y = ∑ j, Solution.heating d w ones j ↔
    ∃! c : ℝ, x = fluxTotal d w ones + c ∧ y = actualWork d w ones + c := by
  rw [actual_exterior d w h,actual_work d w h,←field_closure d w h]
  constructor
  · intro he
    refine ⟨x - exteriorTotal d w,⟨by ring,by linear_combination -he⟩,?_⟩
    rintro c ⟨hx,_⟩
    rw [hx]
    ring
  rintro ⟨c,⟨hx,hy⟩,_⟩
  rw [hx,hy]
  ring

/-- The scalar evaluator starts its drift clock at the left endpoint.
A common choice U = 1 cancels from the increment. For the two absolute
values at this choice use `absolute_endpoints` with `calibrated`. -/
theorem discretize (h : S.Oriented) (ht : d.start = w.start)
    {M N : ℕ} (hm : 0 < M) (hn : 0 < N) {f g : ℝ}
    (hf : f ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1) :
    let A := entryWidth w M
    let B := exitWidth w M
    let x := vector d w d.W 1 A B f g N
    let R := reading d w d.W 1 A B f g N
    Hybrid.channels d w A B f g N = x ∧
    Hybrid.reading d w A B f g N = R ∧
    (∑ j, x j) = R ∧
    R - ∑ j, Solution.heating d w ones j = error w d.W A B f g N ∧
    R = increment d w d.W 1 A B f g N + fluxTotal d w ones - actualWork d w ones ∧
    (∀ b i, recover w (samples d w b i) R A B f g N = x) := by
  obtain ⟨ha,hb⟩ := widths w h hm
  dsimp only
  rw [←effective_drift d w ht]
  have hs := eight_sum d w h hn ha hb hf hg 1
  exact ⟨vector_eq d w h hn ha hb hf hg 1,reading_eq d w h hn ha hb hf hg 1,hs,
    error_eq d w h hn ha hb hf hg 1,field_reading d w h 1,fun b i => recover_scalar d w b i 1 _ hs⟩

theorem sensor_certificate (h : S.Oriented) (b i : Bool) {M N : ℕ} (hm : 0 < M)
    (hn : 0 < N) {f g : ℝ} (hf : f ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1)
    (j : Fin 8) {ε : Fin 4 → ℝ} (he : ∀ k, 0 ≤ ε k) :
    let A := entryWidth w M
    let B := exitWidth w M
    let y := report (samples d w b i) (Hybrid.reading d w A B f g N)
    IsGreatest {v | ∃ η : Fin 4 → ℝ, (∀ k, |η k| ≤ ε k) ∧
      |decode w A B f g N (y+η) j - Hybrid.channels d w A B f g N j| = v}
      (tolerance w N ε j) := by
  obtain ⟨ha,hb⟩ := widths w h hm
  dsimp only
  rw [←exact_decode d w b i h hn ha hb hf hg]
  exact noise_sharp w _ _ _ _ _ _ j he

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.certificate
#print axioms Kasumi.Impact.Boundary.balance_shift
#print axioms Kasumi.Impact.Boundary.discretize
#print axioms Kasumi.Impact.Boundary.sensor_certificate
