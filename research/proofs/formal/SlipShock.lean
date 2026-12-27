import PhaseODE
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! A travelling compressive front through three interacting shear layers.
The fixed laboratory velocities have a common shift (D,c). The variable x
denotes the normal coordinate in the translating frame, z = z₀ - x.
Effective pressures and densities are per unit mixture volume. -/
noncomputable section
namespace Kasumi.SlipShock
open Real Finset PhaseDrag PhaseAffine

abbrev I := Fin 3
abbrev A := Fin 2

theorem final_coord {α : Type*} (x : α) (xs : Fin 2 → α) :
    Matrix.vecCons x xs (2 : Fin 3) = xs 1 := rfl
attribute [local simp] final_coord

def j (i : I) : ℝ := ![1,2,1] i
def s (i : I) : ℝ := ![1,0,-1] i
def u (r z : ℝ) := 2 + r*z
def v (i : I) (z : ℝ) := s i * √6 * z
def rho (r z : ℝ) (i : I) := j i / u r z
def eff (r z : ℝ) (i : I) := j i * (3-u r z)
def p (L : I → ℝ) (r z : ℝ) (i : I) := eff r z i - L i
def T (r z : ℝ) (i : I) := eff r z i / rho r z i
def velocity (r D c z : ℝ) (i : I) : A → ℝ := ![u r z+D,v i z+c]
def E (L : I → ℝ) (r D c z : ℝ) (i : I) :=
  eff r z i + L i + rho r z i * (∑ a, velocity r D c z i a ^ 2) / 2
def k (z : ℝ) (i l : I) : ℝ := ![![0,1/z,0],![1/z,0,1/z],![0,1/z,0]] i l

def mf (r z : ℝ) (i : I) := rho r z i * u r z
def nf (L : I → ℝ) (r D z : ℝ) (i : I) := mf r z i * (u r z + D) + p L r z i
def tf (r c z : ℝ) (i : I) := mf r z i * (v i z + c)
def ef (L : I → ℝ) (r D c z : ℝ) (i : I) :=
  u r z * E L r D c z i + p L r z i * (u r z + D)

variable {r z : ℝ}

theorem j_pos (i : I) : 0 < j i := by fin_cases i <;> norm_num [j]

theorem u_range (hr : r=1 ∨ r= -1) (hz : 0 < z) (hz' : z < 1) :
    0 < u r z ∧ u r z < 3 := by
  rcases hr with rfl|rfl <;> unfold u <;> constructor <;> linarith

theorem positive (hr : r=1 ∨ r= -1) (hz : 0 < z) (hz' : z < 1) (i : I) :
    0 < rho r z i ∧ 0 < eff r z i ∧ 0 < T r z i := by
  obtain ⟨hu,hu'⟩ := u_range hr hz hz'
  have hm : 0 < rho r z i := div_pos (j_pos i) hu
  have hp : 0 < eff r z i := mul_pos (j_pos i) (sub_pos.mpr hu')
  exact ⟨hm,hp,div_pos hp hm⟩

theorem temp (r z : ℝ) (i : I) : T r z i = (3-u r z)*u r z := by
  have hj := j_pos i
  rw [T,eff,rho,div_div_eq_mul_div]
  field_simp; ring

theorem exchange (r z : ℝ) (h : I → I → ℝ) (i : I) : lap h (T r z) i = 0 := by
  simp [lap,temp]

theorem law (hz : 0 < z) : Law (k z) := by
  constructor
  · intro i l
    fin_cases i <;> fin_cases l <;> rfl
  intro i l
  fin_cases i <;> fin_cases l <;> norm_num [k] <;> positivity

theorem forceN (r D c z : ℝ) (i : I) : force (velocity r D c z) (k z) i 0 = 0 := by
  simp [force,lap,velocity]

theorem forceT (r D c : ℝ) (hz : 0 < z) (i : I) :
    force (velocity r D c z) (k z) i 1 = j i * (s i*√6) := by
  fin_cases i <;>
    norm_num [force,lap,Fin.sum_univ_three,velocity,k,v,s,j] <;>
    field_simp

theorem heating (r D c : ℝ) (hz : 0 < z) (i : I) :
    heat (velocity r D c z) (k z) i = 3*j i*z := by
  have he : (√(6:ℝ))^2 = 6 := Real.sq_sqrt (by norm_num)
  fin_cases i <;>
    norm_num [heat,dist2,Fin.sum_univ_two,Fin.sum_univ_three,velocity,k,v,s,j] <;>
    field_simp <;> ring_nf <;> rw [he] <;> ring

theorem drag_pos (r D c : ℝ) (hz : 0 < z) (i : I) :
    0 < heat (velocity r D c z) (k z) i := by
  rw [heating r D c hz]
  exact mul_pos (mul_pos (by norm_num) (j_pos i)) hz

theorem mass (hu : u r z ≠ 0) (i : I) : mf r z i = j i :=
  div_mul_cancel₀ _ hu

theorem normal (L : I → ℝ) (D : ℝ) (hu : u r z ≠ 0) (i : I) :
    nf L r D z i = j i * (3+D) - L i := by
  rw [nf,mass hu,p,eff]; ring

theorem tangent (c : ℝ) (hu : u r z ≠ 0) (i : I) :
    tf r c z i = j i * (v i z + c) := by
  rw [tf,mass hu]

theorem energy (L : I → ℝ) (D c : ℝ) (hr : r=1 ∨ r= -1) (hu : u r z ≠ 0) (i : I) :
    ef L r D c z i = j i*(6 - 3/2*z^2 + (v i z+c)^2/2 + 3*D + D^2/2) - D*L i := by
  simp only [ef,E,Fin.sum_univ_two,velocity,Matrix.cons_val_zero,Matrix.cons_val_one,
    rho,p,eff]
  field_simp
  rcases hr with rfl|rfl <;> unfold u <;> ring

theorem jump (L : I → ℝ) (D c : ℝ) (hz : 0 < z) (hz' : z < 1) (i : I) :
    mf 1 z i = mf (-1) z i ∧
    nf L 1 D z i = nf L (-1) D z i ∧
    tf 1 c z i = tf (-1) c z i ∧
    ef L 1 D c z i = ef L (-1) D c z i ∧
    0 < mf 1 z i ∧ p L 1 z i < p L (-1) z i := by
  have hl := (u_range (r:=1) (.inl rfl) hz hz').1.ne'
  have hr := (u_range (r:=-1) (.inr rfl) hz hz').1.ne'
  rw [mass hl,mass hr,normal L D hl,normal L D hr,tangent c hl,tangent c hr,
    energy L D c (.inl rfl) hl,energy L D c (.inr rfl) hr]
  refine ⟨rfl,rfl,rfl,rfl,j_pos i,sub_lt_sub_right ?_ _⟩
  apply mul_lt_mul_of_pos_left _ (j_pos i)
  unfold u
  linarith only [hz]

theorem z_deriv (z₀ x : ℝ) : HasDerivAt (fun y => z₀-y) (-1) x := by
  simpa using (hasDerivAt_const x z₀).sub (hasDerivAt_id' x)

theorem v_deriv (z₀ x c : ℝ) (i : I) :
    HasDerivAt (fun y => v i (z₀-y)+c) (-(s i*√6)) x := by
  simpa only [v,mul_neg,mul_one] using (((z_deriv z₀ x).const_mul (s i*√6)).add_const c)

theorem curl (r D c z₀ x : ℝ) :
    HasDerivAt (fun y => velocity r D c (z₀-y) 0 1) (-√6) x ∧
    HasDerivAt (fun y => velocity r D c (z₀-y) 2 1) (√6) x ∧ 0 < √(6:ℝ) := by
  refine ⟨?_,?_,Real.sqrt_pos_of_pos (by norm_num)⟩
  · simpa [velocity,s] using v_deriv z₀ x c 0
  simpa [velocity,s] using v_deriv z₀ x c 2

theorem derivative (L : I → ℝ) (D c z₀ x : ℝ) (hr : r=1 ∨ r= -1)
    (hz : 0 < z₀-x) (hz' : z₀-x < 1) (i : I) :
    HasDerivAt (fun y => mf r (z₀-y) i) 0 x ∧
    HasDerivAt (fun y => nf L r D (z₀-y) i) 0 x ∧
    HasDerivAt (fun y => tf r c (z₀-y) i) (-(j i * (s i*√6))) x ∧
    HasDerivAt (fun y => ef L r D c (z₀-y) i)
      (j i * (3*(z₀-x) - (v i (z₀-x)+c)*(s i*√6))) x := by
  have hx := z_deriv z₀ x
  have hc : ContinuousAt (fun y => u r (z₀-y)) x :=
    ((hx.const_mul r).const_add 2).continuousAt
  have hu := hc.eventually_ne (y:=0) (u_range hr hz hz').1.ne'
  have hv := v_deriv z₀ x c i
  refine ⟨(hasDerivAt_const x (j i)).congr_of_eventuallyEq
    (hu.mono (fun _ h => mass h i)), (hasDerivAt_const x (j i*(3+D)-L i)).congr_of_eventuallyEq
    (hu.mono (fun _ h => normal L D h i)), ?_, ?_⟩
  · rw [← mul_neg]
    exact (hv.const_mul (j i)).congr_of_eventuallyEq (hu.mono (fun _ h => tangent c h i))
  have hE := (((((((hasDerivAt_const x (6:ℝ)).sub
      ((hx.pow 2).const_mul (3/2))).add ((hv.pow 2).div_const 2)).add_const (3*D)).add_const
      (D^2/2)).const_mul (j i)).sub_const (D * L i))
  convert hE.congr_of_eventuallyEq (f₁ := fun y => ef L r D c (z₀-y) i)
    (hu.mono (fun _ h => energy L D c hr h i)) using 1
  norm_num
  left; ring

def EulerAt (L : I → ℝ) (h : I → I → ℝ) (r D c z₀ x : ℝ) (i : I) : Prop :=
  let V := velocity r D c (z₀-x)
  let F := force V (k (z₀-x)) i
  HasDerivAt (fun y => mf r (z₀-y) i) 0 x ∧
  HasDerivAt (fun y => nf L r D (z₀-y) i) (-F 0) x ∧
  HasDerivAt (fun y => tf r c (z₀-y) i) (-F 1) x ∧
  HasDerivAt (fun y => ef L r D c (z₀-y) i)
    (heat V (k (z₀-x)) i - lap h (T r (z₀-x)) i - dot (V i) F) x

theorem solves (L : I → ℝ) (h : I → I → ℝ) (D c z₀ x : ℝ) (hr : r=1 ∨ r= -1)
    (hz : 0 < z₀-x) (hz' : z₀-x < 1) (i : I) : EulerAt L h r D c z₀ x i := by
  obtain ⟨hm,hn,ht,he⟩ := derivative L D c z₀ x hr hz hz' i
  simp only [EulerAt,forceN,forceT r D c hz,heating r D c hz,exchange,dot,Fin.sum_univ_two,
    mul_zero,zero_add,sub_zero,neg_zero]
  refine ⟨hm,hn,ht,?_⟩
  convert he using 1
  simp only [velocity,Matrix.cons_val_one,Matrix.cons_val_zero]
  ring

def lab2 (r D c z : ℝ) (i : I) :=
  rho r z i * (∑ a, velocity r D c z i a ^ 2) / (2 * eff r z i)
def rel2 (r z : ℝ) (i : I) := rho r z i * (u r z)^2 / (2 * eff r z i)

theorem relative (hr : r=1 ∨ r= -1) (hz : 0 < z) (hz' : z < 1) (i : I) :
    rel2 r z i = u r z / (2*(3-u r z)) := by
  obtain ⟨hu,hp⟩ := u_range hr hz hz'
  have hj := j_pos i
  have hh := sub_pos.mpr hp
  unfold rel2 rho eff
  field_simp; ring

theorem transonic (hz : 0 < z) (hz' : z < 1) (i : I) :
    1 < rel2 1 z i ∧ rel2 (-1) z i < 1 := by
  rw [relative (.inl rfl) hz hz',relative (.inr rfl) hz hz']
  unfold u
  rw [one_lt_div (by linarith only [hz']),div_lt_one (by linarith only [hz])]
  constructor <;> linarith only [hz]

theorem shift (M : ℝ) (hz : 0 < z) (hz' : z < 1) (i : I) :
    lab2 1 (M * √(2 * T 1 z i) - u 1 z) (-v i z) z i = M^2 := by
  obtain ⟨hr,hp,ht⟩ := positive (.inl rfl) hz hz' i
  simp only [lab2,Fin.sum_univ_two,velocity,Matrix.cons_val_zero,Matrix.cons_val_one,
    add_neg_cancel,zero_pow (by norm_num : 2 ≠ 0),add_zero,add_sub_cancel,
    add_sub_cancel_left,add_sub_cancel_right]
  rw [mul_pow,Real.sq_sqrt (by positivity),T]
  field_simp

/-- The relative shock Mach N and laboratory Mach M at the chosen upstream
phase can be prescribed independently. This keeps both vorticity and drag. -/
theorem prescribe {N M : ℝ} (hN : 1 < N) (hM : 0 ≤ M) (i : I) :
    ∃ z D c, 0 < z ∧ z < 1 ∧ (∀ l, rel2 1 z l = N^2) ∧ √(lab2 1 D c z i) = M := by
  have hx : 1 < N^2 := by nlinarith only [hN]
  let z := 2*(N^2-1)/(2*N^2+1)
  have hu : 0 < 2*N^2+1 := by linarith only [hx]
  have hz : 0 < z := div_pos (by linarith only [hx]) hu
  have hz' : z < 1 := (div_lt_one hu).mpr (by linarith)
  refine ⟨z,M*√(2*T 1 z i) - u 1 z,-v i z,hz,hz',?_,?_⟩
  · intro l
    rw [relative (.inl rfl) hz hz',u,one_mul,div_eq_iff (by linarith only [hz'])]
    unfold z
    field_simp
    ring
  rw [shift M hz hz',Real.sqrt_sq hM]

theorem travelling {N M : ℝ} (hN : 1 < N) (hM : 0 ≤ M) (i : I)
    (L : I → ℝ) (h : I → I → ℝ) :
    ∃ z₀ D c, 0 < z₀ ∧ z₀ < 1 ∧ (∀ l, rel2 1 z₀ l = N^2) ∧
    √(lab2 1 D c z₀ i) = M ∧
    (∀ l, mf 1 z₀ l = mf (-1) z₀ l ∧ nf L 1 D z₀ l = nf L (-1) D z₀ l ∧
      tf 1 c z₀ l = tf (-1) c z₀ l ∧ ef L 1 D c z₀ l = ef L (-1) D c z₀ l ∧
      0 < mf 1 z₀ l ∧ p L 1 z₀ l < p L (-1) z₀ l) ∧
    ∀ r x, (r=1 ∨ r= -1) → 0 < z₀-x → z₀-x < 1 →
      (HasDerivAt (fun y => velocity r D c (z₀-y) 0 1) (-√6) x ∧
       HasDerivAt (fun y => velocity r D c (z₀-y) 2 1) (√6) x ∧ 0 < √(6:ℝ)) ∧
      ∀ l, EulerAt L h r D c z₀ x l ∧ 0 < heat (velocity r D c (z₀-x)) (k (z₀-x)) l := by
  obtain ⟨z₀,D,c,hz,hz',hn,hm⟩ := prescribe hN hM i
  exact ⟨z₀,D,c,hz,hz',hn,hm,jump L D c hz hz',fun r x hr hx hx' =>
    ⟨curl r D c z₀ x,fun l => ⟨solves L h D c z₀ x hr hx hx' l,drag_pos r D c hx l⟩⟩⟩
end Kasumi.SlipShock
#print axioms Kasumi.SlipShock.final_coord
#print axioms Kasumi.SlipShock.j_pos
#print axioms Kasumi.SlipShock.u_range
#print axioms Kasumi.SlipShock.positive
#print axioms Kasumi.SlipShock.temp
#print axioms Kasumi.SlipShock.exchange
#print axioms Kasumi.SlipShock.law
#print axioms Kasumi.SlipShock.forceN
#print axioms Kasumi.SlipShock.forceT
#print axioms Kasumi.SlipShock.heating
#print axioms Kasumi.SlipShock.drag_pos
#print axioms Kasumi.SlipShock.mass
#print axioms Kasumi.SlipShock.normal
#print axioms Kasumi.SlipShock.tangent
#print axioms Kasumi.SlipShock.energy
#print axioms Kasumi.SlipShock.jump
#print axioms Kasumi.SlipShock.z_deriv
#print axioms Kasumi.SlipShock.v_deriv
#print axioms Kasumi.SlipShock.curl
#print axioms Kasumi.SlipShock.derivative
#print axioms Kasumi.SlipShock.solves
#print axioms Kasumi.SlipShock.relative
#print axioms Kasumi.SlipShock.transonic
#print axioms Kasumi.SlipShock.shift
#print axioms Kasumi.SlipShock.prescribe
#print axioms Kasumi.SlipShock.travelling
