import ImpactBoundaryProbe

/-! Identifiability for a fixed stack, known bands, known registrations
and a known step count. The inverse uses three one-sided fluxes, plus
one energy reading. Its inputs do not include the film parameters. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Film Set

variable (d : Setup) {S : Stack} (w : Window S)

def recover (P : Samples) (R A B f g : ℝ) (N : ℕ) : Fin 8 → ℝ :=
  let u := Real.sqrt (inferredSquare w P)
  let q₀ := events w
  let q₁ := resistance w u
  let q₂ := 4 * massTime w * inferredRate w P
  let q₄ := 4 * massTime w * P.seam
  let x := spaceError S A B f g
  let y := timeError w u N
  let z := stopError w u N
  let q₃ := R - (q₀ + q₁ + q₂ + q₄ + x + y + z)
  ![q₀,q₁,q₂,q₃,q₄,x,y,z]

theorem recover_scalar (b i : Bool) {A B f g : ℝ} {N : ℕ} (U R : ℝ)
    (hr : (∑ j, vector d w (drift d w.start) U A B f g N j) = R) :
    recover w (samples d w b i) R A B f g N = vector d w (drift d w.start) U A B f g N := by
  obtain ⟨hu,hv,hs⟩ := infer_rates d w b i
  have hl : 4 * massTime w * fluidRate d = viscous d w := by rw [fluidRate,viscous]; ring
  have hj : 4 * massTime w * jointRate d = slipHeat d w := by rw [jointRate,slipHeat]; ring
  rw [Fin.sum_univ_eight] at hr
  let u := drift d w.start
  change events w + resistance w u + viscous d w + damping d w + slipHeat d w +
    spaceError S A B f g + timeError w u N + stopError w u N = R at hr
  have hz : R - (events w + resistance w u + viscous d w + slipHeat d w +
      spaceError S A B f g + timeError w u N + stopError w u N) = damping d w := by
    linear_combination -hr
  simp only [recover,hu,hv,hs,hl,hj,vector,scalarLedger]
  rw [show drift d w.start = u from rfl,hz]

variable {A B f g : ℝ} {N : ℕ} (h : S.Oriented) (hn : 0 < N)
  (ha : A ∈ Icc 0 (Hybrid.initialSpace w)) (hb : B ∈ Icc 0 (Hybrid.finalSpace w))
  (hf : f ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1)
include h hn ha hb hf hg

theorem recover_channels (b i : Bool) :
    recover w (samples d w b i) (Hybrid.reading d w A B f g N) A B f g N =
      Hybrid.channels d w A B f g N := by
  rw [vector_eq d w h hn ha hb hf hg 1,reading_eq d w h hn ha hb hf hg 1]
  exact recover_scalar d w b i 1 _ (eight_sum d w h hn ha hb hf hg 1)

theorem unique_channels (d' : Setup) {b i b' i' : Bool}
    (hp : samples d w b i = samples d' w b' i')
    (hr : Hybrid.reading d w A B f g N = Hybrid.reading d' w A B f g N) :
    Hybrid.channels d w A B f g N = Hybrid.channels d' w A B f g N := by
  rw [←recover_channels d w h hn ha hb hf hg b i,hp,hr]
  exact recover_channels d' w h hn ha hb hf hg b' i'

theorem identify_heats (b i : Bool) :
    let q := recover w (samples d w b i) (Hybrid.reading d w A B f g N) A B f g N
    ∀ j : Fin 5, q (j.castLE (by decide)) = Solution.heating d w ones j ∧
      0 < q (j.castLE (by decide)) := by
  rw [recover_channels d w h hn ha hb hf hg]
  exact (Hybrid.balance d w h hn A B f g).2.1

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.recover_scalar
#print axioms Kasumi.Impact.Boundary.recover_channels
#print axioms Kasumi.Impact.Boundary.unique_channels
#print axioms Kasumi.Impact.Boundary.identify_heats
