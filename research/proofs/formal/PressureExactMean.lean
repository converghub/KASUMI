import PressureExactLabels

/-! A weighted mean is subtracted only on components whose initial storage vanishes. The shift is invisible initially and enforces opposite-storage orthogonality, including zero total weight. -/
namespace Kasumi.PressureExact
open Finset PressureWork
variable {V E : Type*} [Fintype V] [DecidableEq V] {a : Data V E} (l : Labels a)

def bucket (j : V) := univ.filter (fun i => l.label i=j)

def mean {R : Type*} [Field R] [DecidableEq R] (s t z : V → R) (j : V) :=
  if ∑ i ∈ bucket l j, s i=0 then
    (∑ i ∈ bucket l j, t i*z i)/(∑ i ∈ bucket l j, t i)
  else 0

def shifts {R : Type*} [Field R] [DecidableEq R] (s t z : V → R) (i : V) :=
  mean l s t z (l.label i)

theorem shift_embed (s t z : QVec V) :
    embed (shifts l s t z) = shifts l (embed s) (embed t) (embed z) := by
  funext i
  simp only [embed_at,shifts,mean,←Rat.cast_mul,←Rat.cast_sum,Rat.cast_eq_zero]
  split <;> simp

theorem bucket_at (i j : V) : i ∈ bucket l j ↔ l.label i=j := by
  simp [bucket]

variable {g k : Mesh V E} {s t : QVec V} (hg : Matches a s g) (z : Vec V)

include hg in
theorem zero_shift : invisible g (shifts l g.s k.s z) := by
  constructor
  · funext e
    rw [grad,hg.src,hg.dst,shifts,shifts,l.edge,sub_self]
    rfl
  funext i
  rw [mem_S,shifts,mean]
  split
  · rename_i hs
    have he := (sum_eq_zero_iff_of_nonneg (fun j _ => g.nn j)).mp hs i
      ((bucket_at l i _).mpr rfl)
    rw [he,zero_mul]
    rfl
  rw [mul_zero]
  rfl

theorem weighted_sum (j : V) (hs : ∀ i ∈ bucket l j, g.s i=0) :
    ∑ i ∈ bucket l j, k.s i*(z i-mean l g.s k.s z j)=0 := by
  have hh : ∑ i ∈ bucket l j, g.s i=0 := sum_eq_zero hs
  by_cases hn : ∑ i ∈ bucket l j, k.s i=0
  · have he := (sum_eq_zero_iff_of_nonneg (fun i _ => k.nn i)).mp hn
    exact sum_eq_zero fun i hi => by rw [he i hi,zero_mul]
  simp only [mean,if_pos hh,mul_sub,sum_sub_distrib,←sum_mul]
  rw [mul_div_cancel₀ _ hn,sub_self]

include hg in
theorem weighted_bucket (j : V) (h : Vec V) (hi : invisible g h) :
    ∑ i ∈ bucket l j, k.s i*h i*(z i-shifts l g.s k.s z i)=0 := by
  by_cases hh : ∀ i ∈ bucket l j, h i=0
  · exact sum_eq_zero (fun i h' => by rw [hh i h',mul_zero,zero_mul])
  push_neg at hh
  obtain ⟨x,hx,hn⟩ := hh
  have he (e : E) : h (a.src e)=h (a.dst e) := by
    have hs := congrFun hi.1 e
    rw [grad,hg.src,hg.dst] at hs
    exact (sub_eq_zero.mp hs).symm
  have hc (i : V) (hi : i ∈ bucket l j) : h i=h x :=
    l.constant h he _ _ (((bucket_at l _ _).mp hi).trans ((bucket_at l _ _).mp hx).symm)
  have hs (i : V) (h' : i ∈ bucket l j) : g.s i=0 := by
    have hz := congrFun hi.2 i
    rw [mem_S,hc i h'] at hz
    exact (mul_eq_zero.mp hz).resolve_right hn
  calc
    _ = h x * ∑ i ∈ bucket l j, k.s i*(z i-mean l g.s k.s z j) := by
      rw [mul_sum]
      refine sum_congr rfl fun i h' => ?_
      rw [shifts,(bucket_at l _ _).mp h',hc i h']
      ring
    _ = 0 := by rw [weighted_sum l z j hs,mul_zero]

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.shift_embed
#print axioms Kasumi.PressureExact.bucket_at
#print axioms Kasumi.PressureExact.zero_shift
#print axioms Kasumi.PressureExact.weighted_sum
#print axioms Kasumi.PressureExact.weighted_bucket
