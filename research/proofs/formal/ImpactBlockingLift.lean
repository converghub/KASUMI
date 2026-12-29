import ImpactBlockingScale

/-! Transport a real-field obstruction to the integer arithmetic of the existing checker. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

open Receipt

variable {n : ℕ} {D t p q : ℤ} {data : List Receipt.Row} {l r : Fin data.length}

theorem polynomial_add (x y : Surd.Coeffs) (r : Quote) :
    Surd.polynomial (Surd.plus x y) 0 r =
      Surd.polynomial x 0 r + Surd.polynomial y 0 r := by
  simp only [Surd.polynomial,Surd.plus,Int.cast_add]
  ring

theorem polynomial_mul (a : ℤ) (x : Surd.Coeffs) (r : Quote) :
    Surd.polynomial (Surd.times a x) 0 r = (a:ℝ) * Surd.polynomial x 0 r := by
  simp only [Surd.polynomial,Surd.times,Int.cast_mul]
  ring

theorem clause_model (hD : 0 < D) (t p q : ℤ) (data : List Receipt.Row)
    (l r : Fin data.length) (i : Surd.Cut data.length) :
    let x := Surd.clause (Surd.encode D t p q data l r) i
    let z := widths D t p q data l r i
    x.d = 0 ∧ (x.k:ℝ) = (D:ℝ)^3*z.k ∧
      ∀ s, Surd.polynomial x 0 s = 2*(D:ℝ)^3*eval z 0 s := by
  rcases i with ⟨i,j⟩|b
  · have hl := Surd.encode_sound hD t p q data l r (.inl (i,false))
    have hh := Surd.encode_sound hD t p q data l r (.inl (j,true))
    dsimp only [Surd.clause,Sum.elim_inl]
    refine ⟨?_,?_,fun s => ?_⟩
    · simp [Surd.plus,Surd.encode,Surd.probe]
    · simp only [Surd.plus,Int.cast_add,hl.k,hh.k,widths,width,pairRow,sensor,
        Sum.elim_inl,if_true,Bool.false_eq_true,if_false]
      ring
    rw [polynomial_add,Surd.polynomial_eval hl,Surd.polynomial_eval hh,widths,pair_eval]
    simp only [sensor,Sum.elim_inl,if_true,Bool.false_eq_true,if_false,low,high]
    ring
  have hb := Surd.encode_sound hD t p q data l r (.inr b)
  exact ⟨by cases b <;> rfl,hb.k,fun s => Surd.polynomial_eval hb⟩

def packet (w : Weights (Surd.Cut n)) (a b c : ℤ) : Surd.Obstruction n :=
  ⟨w.i,w.j,w.k,a,b,c⟩

theorem packet_model (hD : 0 < D) (t p q : ℤ) (data : List Receipt.Row)
    (l r : Fin data.length) {E a b c : ℤ} {w : Weights (Surd.Cut data.length)}
    (ha : (a:ℝ) = E*w.a) (hb : (b:ℝ) = E*w.b) (hc : (c:ℝ) = E*w.c) :
    let x := Surd.combine (packet w a b c) (Surd.encode D t p q data l r)
    let Z := widths D t p q data l r
    x.d = 0 ∧ (x.k:ℝ) = (D:ℝ)^3*E*total Z w ∧
      ∀ s, Surd.polynomial x 0 s = 2*(D:ℝ)^3*E*sumAt Z w s := by
  obtain ⟨di,ki,pi⟩ := clause_model hD t p q data l r w.i
  obtain ⟨dj,kj,pj⟩ := clause_model hD t p q data l r w.j
  obtain ⟨dk,kk,pk⟩ := clause_model hD t p q data l r w.k
  dsimp only [Surd.combine,packet]
  refine ⟨?_,?_,fun s => ?_⟩
  · simp only [Surd.plus,Surd.times,di,dj,dk,mul_zero,add_zero]
  · simp only [Surd.plus,Surd.times,Int.cast_add,Int.cast_mul,ha,hb,hc,ki,kj,kk,total]
    ring
  simp only [polynomial_add,polynomial_mul,ha,hb,hc,pi,pj,pk,sumAt]
  ring

theorem vertex_test {x : Surd.Coeffs} (hk : 0 < x.k) (h : ∀ s, Surd.polynomial x 0 s ≤ 0) :
    x.k*x.e + x.a*x.a + x.b*x.b ≤ 0 := by
  have hk' : 0 < (x.k:ℝ) := Int.cast_pos.mpr hk
  have hv := mul_nonpos_of_nonneg_of_nonpos hk'.le
    (h ((x.a:ℝ)/x.k,(x.b:ℝ)/x.k))
  have he : (x.k:ℝ)*x.e + x.a*x.a + x.b*x.b ≤ 0 := by
    apply le_trans _ hv
    apply le_of_eq
    simp only [Surd.polynomial,normSq]
    field_simp
    ring
  exact_mod_cast he

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.polynomial_add
#print axioms Kasumi.Impact.Envelope.Blocking.polynomial_mul
#print axioms Kasumi.Impact.Envelope.Blocking.clause_model
#print axioms Kasumi.Impact.Envelope.Blocking.packet_model
#print axioms Kasumi.Impact.Envelope.Blocking.vertex_test
