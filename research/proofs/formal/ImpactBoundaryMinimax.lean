import ImpactBoundaryReading

/-! Unknown registration of the two axial fronts. The best constant
subtraction is unique, including when a band width vanishes. The
radius certifies the total, without assigning any hidden position. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Film Set

def entryPeak (S : Stack) (A : ℝ) := bandCap S.gas.post.ρ S.gas.a.ρ S.gas.v A
def exitPeak (S : Stack) (B : ℝ) :=
  bandCap (S.solid.ρ / Solid.stretchRatio S.solid S.speed) S.solid.ρ S.speed B

def radius (S : Stack) (A B : ℝ) := (exitPeak S B + entryPeak S A) / 2

variable (d : Setup) {S : Stack} (w : Window S)

def correction (u A B : ℝ) (N : ℕ) :=
  timeError w u N + stopError w u N + (exitPeak S B - entryPeak S A) / 2

def guaranteed (U A B : ℝ) (N : ℕ) (c e : ℝ) :=
  ∀ f ∈ Icc (0:ℝ) 1, ∀ g ∈ Icc (0:ℝ) 1,
    |(reading d w (drift d w.start) U A B f g N - c) - ∑ j, Solution.heating d w ones j| ≤ e

variable {N : ℕ} {A B : ℝ} (h : S.Oriented) (hn : 0 < N)
  (ha : A ∈ Icc 0 (Hybrid.initialSpace w)) (hb : B ∈ Icc 0 (Hybrid.finalSpace w))

include h hn ha hb

theorem signed_range :
    let u := drift d w.start
    let lag := timeError w u N + stopError w u N
    {E | ∃ f ∈ Icc (0:ℝ) 1, ∃ g ∈ Icc (0:ℝ) 1, error w u A B f g N = E} =
      Icc (lag - entryPeak S A) (lag + exitPeak S B) := by
  have he := Hybrid.attainable d w h hn ha hb
  obtain ⟨hl,hr⟩ := cap_values S h A B
  rw [Hybrid.bias,time_error d w hn,stop_error d w hn,hl,hr] at he
  dsimp only [entryPeak,exitPeak]
  rw [←he]
  ext E
  constructor
  · rintro ⟨f,hf,g,hg,rfl⟩
    exact ⟨f,hf,g,hg,by rw [reading_eq d w h hn ha hb hf hg 1,Hybrid.physical,
      error_eq d w h hn ha hb hf hg 1]⟩
  rintro ⟨f,hf,g,hg,hq⟩
  rw [reading_eq d w h hn ha hb hf hg 1,Hybrid.physical,error_eq d w h hn ha hb hf hg 1] at hq
  exact ⟨f,hf,g,hg,hq⟩

theorem minimax_iff (U c e : ℝ) :
    guaranteed d w U A B N c e ↔
      radius S A B + |correction w (drift d w.start) A B N - c| ≤ e := by
  have he := Hybrid.registration d w h hn ha hb c e
  obtain ⟨hl,hr⟩ := cap_values S h A B
  rw [Hybrid.radius,Hybrid.correction,Hybrid.bias,time_error d w hn,stop_error d w hn,hl,hr] at he
  rw [radius,correction,exitPeak,entryPeak,←he]
  constructor
  · intro k f hf g hg
    rw [reading_eq d w h hn ha hb hf hg U]
    exact k f hf g hg
  intro k f hf g hg
  rw [←reading_eq d w h hn ha hb hf hg]
  exact k f hf g hg

theorem unique_center (U c : ℝ) :
    guaranteed d w U A B N c (radius S A B) ↔
      c = correction w (drift d w.start) A B N := by
  rw [minimax_iff d w h hn ha hb,add_le_iff_nonpos_right,abs_nonpos_iff,sub_eq_zero,eq_comm]

theorem recovery_interval (U : ℝ) {f g : ℝ} (hf : f ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1) :
    let u := drift d w.start
    let center := reading d w u U A B f g N - correction w u A B N
    (∑ j, Solution.heating d w ones j) ∈ Icc (center - radius S A B) (center + radius S A B) := by
  have he := (unique_center d w h hn ha hb U _).mpr rfl f hf g hg
  obtain ⟨hl,hr⟩ := abs_le.mp he
  dsimp only
  exact ⟨by linarith only [hr],by linarith only [hl]⟩

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.signed_range
#print axioms Kasumi.Impact.Boundary.minimax_iff
#print axioms Kasumi.Impact.Boundary.unique_center
#print axioms Kasumi.Impact.Boundary.recovery_interval
