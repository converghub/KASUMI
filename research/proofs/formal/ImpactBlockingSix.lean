import ImpactBlockingLadder

/-! Even with both price errors bounded by one quarter, six auxiliary
sites can be essential. The compressive jump is retained. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Six
open Quadratic Set Receipt

open Removal Robust

def data := common ++ [⟨11,0,101,26,20⟩]
def A := table 2 data
def l : Fin 8 := 0
def r : Fin 8 := 1

def full : Certificate 8 :=
  ⟨⟨1,2,10,10⟩,2,5,⟨.inl (2,7),.inl (3,5),.inl (3,6),18,35,7⟩⟩

def bottom (k : Fin 6) : Trial := lo k
def top : Fin 6 → Trial :=
  ![⟨100,90,1000,1000⟩,⟨100,90,1000,1000⟩,⟨100,90,1000,1000⟩,
    ⟨100,112,980,980⟩,⟨100,112,980,1020⟩,⟨100,112,1050,1000⟩]

theorem audited : CappedCheck.check 2 2 data = true := by decide +kernel

theorem hidden : CappedCheck.hidden data l r = true := by decide +kernel

theorem compresses : Compressive A l r :=
  compressive (d := 2) (rows := data) (l := l) (r := r) (by decide +kernel)

theorem full_check : check 2 2 0 0 data l r full = true := by decide +kernel

theorem reduced_check : ∀ k : Fin 6,
    kept 2 2 data l r k.succ.succ (bottom k) = true ∧
    kept 2 2 data l r k.succ.succ (top k) = true := by
  intro k
  fin_cases k <;> decide +kernel

theorem common_noise (k : Fin 6) :
    Removal.offset (bottom k) (top k) ∈ box ∧ Removal.offset (top k) (bottom k) ∈ box := by
  fin_cases k <;> norm_num [box,Removal.offset,prices,value,top,bottom,lo,abs_le]

theorem gap (k : Fin 6) :
    value (top k).E (top k).U - value (bottom k).E (bottom k).U = 101/50 := by
  fin_cases k <;> norm_num [value,top,bottom,lo]

theorem full_minimax (B : ℝ) : (∃ g, HeatRisk 1 0 0 A l r g B) ↔ 1 ≤ B := by
  have he := (report audited hidden (by decide) (by decide) full_check (by decide +kernel)).2.2 B
  simpa only [A,show value 2 2 = 1 by norm_num [value],show value 2 0 = 0 by norm_num [value],
    show scoreOf full / 2 = 1 by norm_num [scoreOf,full,value]] using he

theorem deletion (f : Fin 5 → Fin 8) (B : ℝ)
    (h : ∃ g, NoisyHeat 1 0 0 (A ∘ withEnds l r f) 0 1 box g B) : 101/100 ≤ B := by
  obtain ⟨k,hk⟩ := absent (f := f)
  obtain ⟨hx,hy⟩ := reduced_check k
  have hh := conflict (f := f) (B := B) (by decide) audited hx hy hk
    (by fin_cases k <;> decide) (by fin_cases k <;> decide)
    (common_report (common_noise k)) (by rw [show value 2 2 = 1 by norm_num [value]]; exact h)
  rw [gap] at hh
  linarith

def lowTicket : Surd.Witness 8 :=
  ⟨0,1,⟨-1,0⟩,⟨10,0⟩,⟨10,0⟩,.inl (2,false),.inl (3,false),.inl (4,false),
    ⟨1,0⟩,⟨1,0⟩,⟨1,0⟩⟩

def highTicket : Surd.Witness 8 :=
  ⟨0,1,⟨1,0⟩,⟨10,0⟩,⟨10,0⟩,.inl (7,true),.inl (5,true),.inl (6,true),
    ⟨2,0⟩,⟨3,0⟩,⟨3,0⟩⟩

theorem lowCheck : Surd.check 2 2 0 0 data l r lowTicket true = true := by decide +kernel

theorem highCheck : Surd.check 2 2 0 0 data l r highTicket false = true := by decide +kernel

theorem band : Range A l r (screened 1 (target A l r) 0 0) (-1) 1 := by
  have h := Surd.certified audited hidden (by decide) (by decide) lowCheck highCheck
    (m := 0) (e := 1) (by decide +kernel)
  simpa [A,value,Surd.energy,Radical.lift,lowTicket,highTicket] using h

theorem optimal (N : Set Quote) : NoisyHeat 1 0 0 A l r N (fun _ => 300) 1 := by
  intro F hF hr z hz
  have h := (band.exactValue (F (target A l r))).mp ⟨F,hF,hr,rfl⟩
  rw [spread,if_neg (by norm_num : (-1:ℝ) ≠ 1),mem_Ioo] at h
  have hr' : (A r).U = 300 := by
    norm_num [A,table,data,common,r,right,reading,List.get,value]
  rw [dissipation,(hr r).1,hr',abs_le]
  dsimp only
  exact ⟨by linarith only [h.2],by linarith only [h.1]⟩

theorem sharp :
    Compressive A l r ∧ Convex ℝ box ∧
    (∀ B, (∃ g, NoisyHeat 1 0 0 A l r box g B) ↔ 1 ≤ B) ∧
    ∀ f : Fin 5 → Fin 8, ¬ ∃ g, NoisyHeat 1 0 0 (A ∘ withEnds l r f) 0 1 box g 1 := by
  refine ⟨compresses,box_convex,exact_box box_nonempty full_minimax (optimal box),fun f h => ?_⟩
  have hh := deletion f 1 h
  norm_num at hh

end Kasumi.Impact.Envelope.Blocking.Six
#print axioms Kasumi.Impact.Envelope.Blocking.Six.audited
#print axioms Kasumi.Impact.Envelope.Blocking.Six.hidden
#print axioms Kasumi.Impact.Envelope.Blocking.Six.compresses
#print axioms Kasumi.Impact.Envelope.Blocking.Six.full_check
#print axioms Kasumi.Impact.Envelope.Blocking.Six.reduced_check
#print axioms Kasumi.Impact.Envelope.Blocking.Six.common_noise
#print axioms Kasumi.Impact.Envelope.Blocking.Six.gap
#print axioms Kasumi.Impact.Envelope.Blocking.Six.full_minimax
#print axioms Kasumi.Impact.Envelope.Blocking.Six.deletion
#print axioms Kasumi.Impact.Envelope.Blocking.Six.lowCheck
#print axioms Kasumi.Impact.Envelope.Blocking.Six.highCheck
#print axioms Kasumi.Impact.Envelope.Blocking.Six.band
#print axioms Kasumi.Impact.Envelope.Blocking.Six.optimal
#print axioms Kasumi.Impact.Envelope.Blocking.Six.sharp
