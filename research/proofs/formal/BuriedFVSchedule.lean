import BuriedFVPath

/-! All nonnegative step lists with elapsed time in the measurement window are legal, as are all their prefixes. The exact slip gain is a scalar product of damping factors. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

structure Schedule (a : Range) (H : List ℝ) : Prop where
  nonneg : ∀ h ∈ H, 0 ≤ h
  finish : H.sum ≤ window a

theorem allowed_time (w : Schedule a H) : H.sum ∈ Icc 0 (window a) :=
  ⟨List.sum_nonneg w.nonneg,w.finish⟩

theorem entry (w : Schedule a H) (hh : h ∈ H) : h ∈ Icc 0 (window a) :=
  ⟨w.nonneg h hh,(List.single_le_sum w.nonneg h hh).trans w.finish⟩

theorem earlier (w : Schedule a (h::H)) : Schedule a H := by
  have he := w.finish
  rw [List.sum_cons] at he
  exact ⟨fun t ht => w.nonneg _ (List.mem_cons_of_mem _ ht),
    by linarith only [he,w.nonneg h List.mem_cons_self]⟩

theorem accepts (m : Method) (w : Schedule a H) : Legal a m H := by
  intro t ht
  cases m
  · exact (entry w ht).1
  exact safe (entry w ht)

theorem schedule_append {J : List ℝ} (w : Schedule a (H++J)) :
    Schedule a H ∧ Schedule a J := by
  have hh (t : ℝ) (ht : t ∈ H) := w.nonneg t (List.mem_append.mpr (.inl ht))
  have hj (t : ℝ) (ht : t ∈ J) := w.nonneg t (List.mem_append.mpr (.inr ht))
  have he := w.finish
  rw [List.sum_append] at he
  exact ⟨⟨hh,by linarith only [he,List.sum_nonneg hj]⟩,
    ⟨hj,by linarith only [he,List.sum_nonneg hh]⟩⟩

def gain (a : Range) (m : Method) (H : List ℝ) := (H.map (damping a m)).prod
def changeU (a : Range) (m : Method) (H : List ℝ) :=
  heat a (seed a) (seed a*gain a m H)
def changeExact (a : Range) (t : ℝ) := heat a (seed a) (continuousZ a (seed a) t)
def changeProjected (a : Range) (t : ℝ) := heat a (seed a) (projected a t)

theorem gain_cons (a : Range) (m : Method) (h : ℝ) (H : List ℝ) :
    gain a m (h::H) = damping a m h*gain a m H := by simp [gain]

theorem run_gain (a : Range) (m : Method) (z d : ℝ) (H : List ℝ) :
    (run a m z d H).1 = z*gain a m H := by
  induction H generalizing z d with
  | nil => simp [run,gain]
  | cons t J ih => rw [run,ih,gain_cons,mul_assoc]

theorem path_gain (w : Legal a m H) {Q : Row}
    (hr : Path D L hL m H (row a D α (seed a) (spread a)) Q) :
    Balances a L hL (start a D B α) (Q B) (changeU a m H) := by
  have he := final_balance D B α L hL (initial a) w
  rw [run_gain] at he
  rw [(path_iff D α L hL (initial a) w).mp hr]
  exact he

theorem shadow_gain (ht : t ∈ Icc 0 (window a)) : changeProjected a t = 16*t*seed a := by
  rw [changeProjected,heat,projected,mul_pow,square_amp ht]
  linear_combination 16*t*seed a*seed_reciprocal a

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.allowed_time
#print axioms Kasumi.BuriedFV.entry
#print axioms Kasumi.BuriedFV.earlier
#print axioms Kasumi.BuriedFV.accepts
#print axioms Kasumi.BuriedFV.schedule_append
#print axioms Kasumi.BuriedFV.gain_cons
#print axioms Kasumi.BuriedFV.run_gain
#print axioms Kasumi.BuriedFV.path_gain
#print axioms Kasumi.BuriedFV.shadow_gain
