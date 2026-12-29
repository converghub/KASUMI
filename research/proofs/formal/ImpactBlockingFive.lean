import ImpactBlockingLadder

/-! With pressure observed exactly and no restriction on temperature
error, five auxiliary sites can be essential. The compressive jump is retained. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Five
open Quadratic Set Receipt

open Removal Robust

def data := common
def A := table 2 data
def l : Fin 7 := 0
def r : Fin 7 := 1

def full : Certificate 7 :=
  ⟨⟨1,2,10,10⟩,2,5,⟨.inl (2,5),.inl (3,6),.inl (4,6),2,1,1⟩⟩

def bottom (k : Fin 5) : Trial := lo k.castSucc
def top : Fin 5 → Trial :=
  ![⟨100,90,1020,1000⟩,⟨100,90,990,1000⟩,⟨100,90,990,1000⟩,
    ⟨100,112,1000,980⟩,⟨100,112,1000,1020⟩]

theorem audited : CappedCheck.check 2 2 data = true := by decide +kernel

theorem hidden : CappedCheck.hidden data l r = true := by decide +kernel

theorem compresses : Compressive A l r :=
  compressive (d := 2) (rows := data) (l := l) (r := r) (by decide +kernel)

theorem full_check : check 2 2 0 0 data l r full = true := by decide +kernel

theorem reduced_check : ∀ k : Fin 5,
    kept 2 2 data l r k.succ.succ (bottom k) = true ∧
    kept 2 2 data l r k.succ.succ (top k) = true := by
  intro k
  fin_cases k <;> decide +kernel

theorem common_noise (k : Fin 5) :
    Removal.offset (bottom k) (top k) ∈ Removal.vertical ∧ Removal.offset (top k) (bottom k) ∈ Removal.vertical := by
  fin_cases k <;> norm_num [Removal.vertical,Removal.offset,prices,value,top,bottom,lo]

theorem gap (k : Fin 5) :
    value (top k).E (top k).U - value (bottom k).E (bottom k).U = 101/50 := by
  fin_cases k <;> norm_num [value,top,bottom,lo]

theorem full_minimax (B : ℝ) : (∃ g, HeatRisk 1 0 0 A l r g B) ↔ 1 ≤ B := by
  have he := (report audited hidden (by decide) (by decide) full_check (by decide +kernel)).2.2 B
  simpa only [A,show value 2 2 = 1 by norm_num [value],show value 2 0 = 0 by norm_num [value],
    show scoreOf full / 2 = 1 by norm_num [scoreOf,full,value]] using he

theorem deletion (f : Fin 4 → Fin 7) (B : ℝ)
    (h : ∃ g, NoisyHeat 1 0 0 (A ∘ withEnds l r f) 0 1 Removal.vertical g B) : 101/100 ≤ B := by
  obtain ⟨k,hk⟩ := absent (f := f)
  obtain ⟨hx,hy⟩ := reduced_check k
  have hh := conflict (f := f) (B := B) (by decide) audited hx hy hk
    (by fin_cases k <;> decide) (by fin_cases k <;> decide)
    (common_report (common_noise k)) (by rw [show value 2 2 = 1 by norm_num [value]]; exact h)
  rw [gap] at hh
  linarith

theorem estimator :
    predict (heatEstimator 2 2 0 0 data l r full) = fun s => 305-s.1/2 := by
  have hc : (formula 2 2 0 0 data l r full.support).denominator = 128 ∧
      (formula 2 2 0 0 data l r full.support).offset = -640 ∧
      (formula 2 2 0 0 data l r full.support).pressure = 64 ∧
      (formula 2 2 0 0 data l r full.support).temperature = 0 := by decide +kernel
  have hr : (A r).U = 300 := by
    norm_num [A,table,data,common,r,right,reading,List.get,value]
  funext s
  rw [heatEstimator,predict_transform,predict,decode]
  dsimp only
  change _ + (A r).U = _
  rw [hc.1,hc.2.1,hc.2.2.1,hc.2.2.2,hr]
  norm_num [value]
  ring

theorem optimal : NoisyHeat 1 0 0 A l r Removal.vertical (fun s => 305-s.1/2) 1 := by
  have he := (report audited hidden (by decide) (by decide) full_check (by decide +kernel)).2.1
  rw [estimator,show value 2 2 = 1 by norm_num [value],
    show value 2 0 = 0 by norm_num [value],
    show scoreOf full / 2 = 1 by norm_num [scoreOf,full,value]] at he
  intro F hF hr z hz
  change z.1 = 0 at hz
  simpa only [Prod.fst_add,hz,add_zero] using he F hF hr

theorem lift_pressure {ι : Type*} {D : ι → Reading} {i j : ι} {g : ℝ → ℝ} {B : ℝ}
    (hg : HeatRisk 1 0 0 D i j (g ∘ Prod.fst) B) :
    NoisyHeat 1 0 0 D i j Removal.vertical (g ∘ Prod.fst) B := by
  intro F hF hr z hz
  change z.1 = 0 at hz
  simpa only [Function.comp_apply,Prod.fst_add,hz,add_zero] using hg F hF hr

theorem sharp :
    Compressive A l r ∧
    (∀ B, (∃ g, NoisyHeat 1 0 0 A l r Removal.vertical g B) ↔ 1 ≤ B) ∧
    ∀ f : Fin 4 → Fin 7, ¬ ∃ g : ℝ → ℝ,
      HeatRisk 1 0 0 (A ∘ withEnds l r f) 0 1 (g ∘ Prod.fst) 1 := by
  refine ⟨compresses,exact_box scalar_nonempty full_minimax optimal,?_⟩
  rintro f ⟨g,hg⟩
  have hh := deletion f 1 ⟨_,lift_pressure hg⟩
  norm_num at hh

end Kasumi.Impact.Envelope.Blocking.Five
#print axioms Kasumi.Impact.Envelope.Blocking.Five.audited
#print axioms Kasumi.Impact.Envelope.Blocking.Five.hidden
#print axioms Kasumi.Impact.Envelope.Blocking.Five.compresses
#print axioms Kasumi.Impact.Envelope.Blocking.Five.full_check
#print axioms Kasumi.Impact.Envelope.Blocking.Five.reduced_check
#print axioms Kasumi.Impact.Envelope.Blocking.Five.common_noise
#print axioms Kasumi.Impact.Envelope.Blocking.Five.gap
#print axioms Kasumi.Impact.Envelope.Blocking.Five.full_minimax
#print axioms Kasumi.Impact.Envelope.Blocking.Five.deletion
#print axioms Kasumi.Impact.Envelope.Blocking.Five.estimator
#print axioms Kasumi.Impact.Envelope.Blocking.Five.optimal
#print axioms Kasumi.Impact.Envelope.Blocking.Five.lift_pressure
#print axioms Kasumi.Impact.Envelope.Blocking.Five.sharp
