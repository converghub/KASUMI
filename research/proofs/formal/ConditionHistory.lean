import ConditionPrefix

/-! A single exact prefix suffices for every compatible full lower-order history. The implementation reads no hidden pressure vector. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open Buried.Moment Buried.Moment.Higher

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : Data} {P : List Device} {f : Device}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def jets (N : ℕ) (P : List Device) (i : Fin P.length) :=
  power N (P.get i).degree (P.get i).origin
def epochs (P : List Device) (i : Fin P.length) := ((P.get i).time:ℝ)
def centers (N : ℕ) (P : List Device) (i : Fin P.length) := (-1:ℝ)^N*(P.get i).center
def widths (P : List Device) (i : Fin P.length) := ((P.get i).error:ℝ)

theorem decode_channel (P : List Device) (N : ℕ) (A : Train a) (i : Fin P.length) :
    |signal (jets N P) A i-centers N P i| ≤ widths P i ↔ Match A (P.get i) := by
  simp only [signal,jets,power_zero,test_scale,centers,widths,←mul_sub,abs_mul,
    abs_pow,abs_neg,abs_one,one_pow,one_mul,Match]

theorem pressure_iff (hp : Okay a P) (N : ℕ) (A : Train a) :
    sample D g y₀ α (jets N P) A (epochs P)-centers N P ∈ box (widths P) ↔
      ∀ f∈P, Match A f := by
  have ht : ∀ i, 0≤epochs P i := fun i => (hp _ (List.get_mem _ i)).2.1.1
  rw [physical D g y₀ α _ _ ht]
  constructor
  · intro hh f hf
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf
    exact (decode_channel P N A i).mp (hh i)
  exact fun h i => (decode_channel P N A i).mpr (h _ (List.get_mem _ i))

theorem before (h : Basis o a) (hb : Agrees D g y₀ α B o.s o.n (realRow o.raw)) :
    Agrees D g y₀ α A o.s o.n (realRow o.raw) ↔
      history D g y₀ α L hL A (o.n-1)=history D g y₀ α L hL B (o.n-1) := by
  have hn := h.length
  rw [observation_iff D g y₀ α L hL (by omega : 1≤o.n-1),
    scan_iff D g y₀ α h.sample]
  have he := (scan_iff D g y₀ α h.sample).mp hb
  exact ⟨fun hh i hi => (hh i (by omega)).symm.trans (he i (by omega)),
    fun hh i hi => (he i hi).trans (hh i (by omega)).symm⟩

theorem record_iff (h : Basis o a) (hp : Okay a P)
    (hb : Agrees D g y₀ α B o.s o.n (realRow o.raw)) :
    Measured D g y₀ α (plain o) P A ↔
      record D g y₀ α L hL o.n (jets o.n P) (epochs P) (box (widths P)) A
        (history D g y₀ α L hL B (o.n-1)) (centers o.n P) := by
  rw [unrestricted D g y₀ α h,MeasuredPrefix,before D g y₀ α L hL h hb,record,
    pressure_iff D g y₀ α hp]

end Kasumi.Condition
#print axioms Kasumi.Condition.decode_channel
#print axioms Kasumi.Condition.pressure_iff
#print axioms Kasumi.Condition.before
#print axioms Kasumi.Condition.record_iff
