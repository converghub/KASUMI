import medium_fb_global
import medium_fb_shell_local
import medium_fb_shell_bound
import medium_fb_axial
import medium_fb_core

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback
open Set Filter Driven
open scoped Topology NNReal

variable {n : ℕ} (S : Model n) {z : Phase n} {x : ℝ → Phase n} {t : ℝ}

def mechanical (β s t : ℝ) (z : Phase n) :=
  energy S z - inside z + S.d.ρs*S.d.A*(sleeveSpeed S.d β s t)^2/2

def input (β s t : ℝ) (z : Phase n) :=
  -S.p t * h z + β*s*(sleeveSpeed S.d β s t+s)

def five (β s : ℝ) (z : Phase n) : Fin 5 → ℝ :=
  ![heatBulk S z, shellDrag S.d (q z) (h z), shellLiquid S.d (q z) (h z),
    shellSolid S.d (q z) (h z), β*s^2]

theorem five_nonneg (hz : z ∈ admissible n) {β : ℝ} (hb : 0 ≤ β) (s : ℝ) (i : Fin 5) :
    0 ≤ five S β s z i := by
  obtain ⟨_,hd,hμ,hη⟩ := shell_positive S.good (show 0 < q z from q_pos hz _) (h z)
  have hg := (heat_nonneg S hz).1
  have hs := mul_nonneg hb (sq_nonneg s)
  fin_cases i <;> simp [five] <;> assumption

theorem five_sum (β s : ℝ) (z : Phase n) :
    (∑ i, five S β s z i) = heatBulk S z + loss S z + β*s^2 := by
  simp [Fin.sum_univ_succ,five,loss]
  ring

/-- Gas viscous work enters gas energy. It must be counted as a loss of
mechanical energy exactly once. Positive compression heats the gas. -/
structure Coupling (β s t : ℝ) (x : ℝ → Phase n) : Prop where
  gas : HasDerivAt (fun r => inside (x r)) (compression (x t) + heatBulk S (x t)) t
  radial : ∃ T U, LoadBalance S.d (q (x t)) (h (x t)) (accel S (x t) (Fin.last n))
      (pressure S (x t) (Fin.last n)) (pressure S (x t) (Fin.last n) - S.p t) T U ∧
    ShellLocal S.d (fun r => q (x r)) (fun r => h (x r)) t
      (accel S (x t) (Fin.last n)) T U
  axial : SleeveLaws S.d (q (x t)) β s t
  sign : ∀ i, 0 ≤ five S β s (x t) i
  power : HasDerivAt (fun r => mechanical S β s r (x r))
    (input S β s t (x t) - compression (x t) - ∑ i, five S β s (x t) i) t

variable {u : Phase n} {T : ℝ}

theorem match_power (hu : u.1 = 0) (hx : Path (flow S) (admissible n) u T x)
    {β : ℝ} (hb : 0 ≤ β) (s : ℝ) (ht : t ∈ Icc 0 T) : Coupling S β s t x := by
  obtain ⟨hz,hd⟩ := hx.2 t ht
  have hq : 0 < q (x t) := q_pos hz _
  have hg := gas_ledger S hz hd
  have hc := clock S hu hx ht
  refine ⟨hg,?_,sleeve_laws S.good S.ref hq β s t,five_nonneg S hz hb s,?_⟩
  · obtain ⟨F,G,hb'⟩ := stresses S hz
    rw [hc] at hb'
    exact ⟨F,G,hb',shell_local S.good hq (Q_rate S hd _) (H_rate S hd _) hb'⟩
  · have he := energy_rate S hz hd
    rw [hc] at he
    refine ((he.sub hg).add (sleeve_power S.good β s t)).congr_deriv ?_
    rw [five_sum,input]
    ring

theorem group_floor (hx : Path (flow S) (admissible n) u T x)
    (ht : t ∈ Icc 0 T) (A : Finset (Fin (n+1))) {m : Row n} {c : ℝ}
    (hc : 0 ≤ c) (hk : ∀ i ∈ A, c * m i ^ 2 ≤ K u i) :
    c * (∑ i ∈ A, m i)^2 ≤
      (∑ i ∈ A, internal (x t) i) * (∑ i ∈ A, V (x t) i) :=
  core_bound_on (q := Q (x t)) (k := K (x t)) (m := m) A hc
    (fun i _ => jumps (hx.2 t ht).1 i)
    (fun i hi => (hk i hi).trans (entropy S hx ht i))

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.five_nonneg
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.five_sum
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.match_power
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.group_floor
