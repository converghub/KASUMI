import FanSensors

/-! Pointwise measurement errors propagate through actual segmented section integrals and then through arbitrary sums. Each segment may use a different measured profile and error density. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open intervalIntegral


abbrev Signal := ℝ → Channels
structure Band where
  left : ℝ
  right : ℝ
  data : Signal

def integralPair (l r : ℝ) (F : Signal) : Channels :=
  (∫ x in l..r, (channels (F x)).1,∫ x in l..r, (channels (F x)).2)
def readPair (b : Band) := integralPair b.left b.right b.data
def observePair (B : List Band) := (B.map readPair).sum
def flat (b : Band) (v : Channels) :=
  ∀ x ∈ Icc b.left b.right, channels (b.data x)=v
def controlled (a : Range) (b : Band) :=
  b.left ≤ b.right ∧ (∀ x ∈ Icc b.left b.right, Regular a (b.data x)) ∧ ∃ v, flat b v

structure Approx (a : Range) (b : Band) (f : Signal) (E : ℝ → ℝ) : Prop where
  first : IntervalIntegrable (fun x => (channels (f x)).1) MeasureTheory.volume b.left b.right
  second : IntervalIntegrable (fun x => (channels (f x)).2) MeasureTheory.volume b.left b.right
  error : IntervalIntegrable E MeasureTheory.volume b.left b.right
  estimate : ∀ x ∈ Icc b.left b.right,
    noise (b.data x) (f x) (E x) ∨ sensorError a (f x) (b.data x) ≤ E x

inductive Survey (a : Range) : List Band → ℝ → Channels → Prop
  | empty : Survey a [] 0 0
  | cons {b : Band} {B : List Band} {U : ℝ} {y : Channels} {f : Signal} {E : ℝ → ℝ}
    (h : Approx a b f E) (s : Survey a B U y) :
    Survey a (b::B) ((∫ x in b.left..b.right, E x)+U) (integralPair b.left b.right f+y)

variable {a : Range} {l r : ℝ} {f : Signal} {E : ℝ → ℝ} {b : Band} {v : Channels}

theorem flat_value (h : b.left ≤ b.right) (hv : flat b v) :
    readPair b=((b.right-b.left)*v.1,(b.right-b.left)*v.2) := by
  have he (x : ℝ) (hx : x ∈ uIcc b.left b.right) : channels (b.data x)=v :=
    hv x ((uIcc_of_le h) ▸ hx)
  unfold readPair integralPair
  rw [integral_congr (g:=fun _ => v.1) (fun x hx => congrArg Prod.fst (he x hx)),
    integral_congr (g:=fun _ => v.2) (fun x hx => congrArg Prod.snd (he x hx)),
    integral_const,integral_const,smul_eq_mul,smul_eq_mul]

theorem integrated_noise (h : controlled a b) (hf : Approx a b f E) :
    gap₁ (integralPair b.left b.right f) (readPair b) ≤ ∫ x in b.left..b.right, E x := by
  obtain ⟨hl,hr,v,hv⟩ := h
  have he (x : ℝ) (hx : x ∈ Icc b.left b.right) : gap₁ (channels (f x)) v ≤ E x := by
    rw [←hv x hx]
    exact (hf.estimate x hx).elim (sensor_deadband (hr x hx))
      (fun hz => (sensor_lipschitz (hr x hx) _).trans hz)
  rw [flat_value hl hv]
  simp only [gap₁,integralPair]
  rw [←smul_eq_mul,←smul_eq_mul,←integral_const,←integral_const,
    ←integral_sub hf.first intervalIntegrable_const,←integral_sub hf.second intervalIntegrable_const]
  have hu := (hf.first.sub (intervalIntegrable_const (c:=v.1))).abs
  have hw := (hf.second.sub (intervalIntegrable_const (c:=v.2))).abs
  apply (add_le_add (abs_integral_le_integral_abs hl) (abs_integral_le_integral_abs hl)).trans
  rw [←integral_add hu hw]
  exact integral_mono_on hl (hu.add hw) hf.error he

theorem combine_noise {B : List Band} {e : ℝ} {y : Channels}
    (hb : ∀ b ∈ B, controlled a b) (hs : Survey a B e y) : gap₁ y (observePair B) ≤ e := by
  induction hs with
  | empty => simp [observePair,gap₁]
  | @cons b B U y f E h s ih =>
    simp only [observePair,List.map_cons,List.sum_cons]
    exact (gap_add _ _ _ _).trans (add_le_add
      (integrated_noise (hb b List.mem_cons_self) h)
      (ih (fun c hc => hb c (List.mem_cons_of_mem _ hc))))

end Kasumi.Fan
#print axioms Kasumi.Fan.flat_value
#print axioms Kasumi.Fan.integrated_noise
#print axioms Kasumi.Fan.combine_noise
