import PressureExactConjugate

/-! A rational expression evaluated at two specializations preserves zero, including total division and singular cases. -/
noncomputable section
namespace Kasumi.PressureExact
open Polynomial Finset
open scoped Polynomial

variable {x : ℝ} {y : ℂ} {s u : ℝ} {t v : ℂ}

def Tracks (x : ℝ) (y : ℂ) (s : ℝ) (t : ℂ) :=
  ∃ p q : ℚ[X], aeval x q ≠ 0 ∧ aeval y q ≠ 0 ∧
    s = aeval x p / aeval x q ∧ t = aeval y p / aeval y q

theorem tracks_zero : Tracks x y 0 0 :=
  ⟨0,1,by simp⟩

theorem tracks_one : Tracks x y 1 1 :=
  ⟨1,1,by simp⟩

theorem tracks_parameter : Tracks x y x y :=
  ⟨X,1,by simp⟩

theorem tracks_rat (r : ℚ) : Tracks x y r r :=
  ⟨C r,1,by simp⟩

theorem tracks_mul (a : Tracks x y s t) (b : Tracks x y u v) :
    Tracks x y (s*u) (t*v) := by
  obtain ⟨p,q,hq,hr,rfl,rfl⟩ := a
  obtain ⟨f,g,hg,hh,rfl,rfl⟩ := b
  exact ⟨p*f,q*g,by simpa using mul_ne_zero hq hg,by simpa using mul_ne_zero hr hh,
    by simp only [map_mul,div_mul_div_comm],by simp only [map_mul,div_mul_div_comm]⟩

theorem tracks_add (a : Tracks x y s t) (b : Tracks x y u v) :
    Tracks x y (s+u) (t+v) := by
  obtain ⟨p,q,hq,hr,rfl,rfl⟩ := a
  obtain ⟨f,g,hg,hh,rfl,rfl⟩ := b
  exact ⟨p*g+q*f,q*g,by simpa using mul_ne_zero hq hg,by simpa using mul_ne_zero hr hh,
    by rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ hq hg],
    by rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ hr hh]⟩

theorem tracks_sub (a : Tracks x y s t) (b : Tracks x y u v) :
    Tracks x y (s-u) (t-v) := by
  have h := tracks_add a (tracks_mul (tracks_rat (-1)) b)
  simpa [sub_eq_add_neg] using h

theorem tracks_sum {ι : Type*} {a : ι → ℝ} {b : ι → ℂ}
    (l : Finset ι) (h : ∀ i, Tracks x y (a i) (b i)) :
    Tracks x y (∑ i ∈ l, a i) (∑ i ∈ l, b i) := by
  classical
  induction l using Finset.induction_on with
  | empty => simpa using (tracks_zero (x:=x) (y:=y))
  | @insert i l hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact tracks_add (h i) ih

theorem tracks_real (a : Tracks x y s t) (hy : y.im = 0) : t.im = 0 := by
  obtain ⟨p,q,_,_,_,rfl⟩ := a
  have he : y = (y.re:ℂ) := by apply Complex.ext <;> simp [hy]
  rw [he,eval_real,eval_real,←Complex.ofReal_div,Complex.ofReal_im]

variable (h : Related x y)
include h

theorem tracks_iff (a : Tracks x y s t) : s=0 ↔ t=0 := by
  obtain ⟨p,q,hq,hr,rfl,rfl⟩ := a
  rw [_root_.div_eq_zero_iff,_root_.div_eq_zero_iff,or_iff_left hq,or_iff_left hr,h p]

theorem tracks_eq (a : Tracks x y s t) (b : Tracks x y u v) : s=u ↔ t=v := by
  simpa only [sub_eq_zero] using tracks_iff h (tracks_sub a b)

theorem tracks_inv (a : Tracks x y s t) : Tracks x y s⁻¹ t⁻¹ := by
  by_cases hs : s = 0
  · have ht := (tracks_iff h a).mp hs
    rw [hs,ht,inv_zero,inv_zero]
    exact tracks_zero
  obtain ⟨p,q,hq,_,rfl,rfl⟩ := a
  have hp : aeval x p ≠ 0 := fun he => hs (by rw [he,zero_div])
  exact ⟨q,p,hp,mt (h p).mpr hp,by rw [inv_div],by rw [inv_div]⟩

theorem tracks_div (a : Tracks x y s t) (b : Tracks x y u v) :
    Tracks x y (s/u) (t/v) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact tracks_mul a (tracks_inv h b)

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.tracks_zero
#print axioms Kasumi.PressureExact.tracks_one
#print axioms Kasumi.PressureExact.tracks_parameter
#print axioms Kasumi.PressureExact.tracks_rat
#print axioms Kasumi.PressureExact.tracks_mul
#print axioms Kasumi.PressureExact.tracks_add
#print axioms Kasumi.PressureExact.tracks_sub
#print axioms Kasumi.PressureExact.tracks_sum
#print axioms Kasumi.PressureExact.tracks_real
#print axioms Kasumi.PressureExact.tracks_iff
#print axioms Kasumi.PressureExact.tracks_eq
#print axioms Kasumi.PressureExact.tracks_inv
#print axioms Kasumi.PressureExact.tracks_div
