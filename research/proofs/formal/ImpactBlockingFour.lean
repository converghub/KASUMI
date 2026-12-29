import ImpactBlockingReport

/-! Four auxiliary sites are sometimes necessary to fix the minimax radius,
even with both shock states retained. Deleting any one raises it by one eighth.
Here all input numbers have denominator two. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Four
open Quadratic Set Receipt

def left : Receipt.Row := ⟨98,0,-226,2,18⟩
def right : Receipt.Row := ⟨20,18,242,22,32⟩
def data : List Receipt.Row :=
  [left,right,⟨10,0,109,22,20⟩,⟨30,0,-91,18,20⟩,⟨20,-10,-80,20,12⟩,⟨20,10,120,20,28⟩]
def A := table 2 data
def l : Fin 6 := 0
def r : Fin 6 := 1

def full : Certificate 6 :=
  ⟨⟨1,2,10,10⟩,2,4,⟨.inl (2,4),.inl (2,4),.inl (3,5),1,1,2⟩⟩

def pick (k : Fin 4) : Fin 5 → Fin 6 :=
  ![0,1,![3,2,2,2] k,![4,4,3,3] k,![5,5,5,4] k]

def reduced (k : Fin 4) :=
  [left,right,data.get (pick k 2),data.get (pick k 3),data.get (pick k 4)]

def small (k : Fin 4) : Certificate 5 :=
  ⟨⟨4,9,![38,42,40,40] k,![40,40,38,42] k⟩,2,![2,2,4,4] k,
    if k.val < 2 then ⟨.inl (2,3),.inl (2,3),.inl (2,4),1,1,2⟩
    else ⟨.inl (2,4),.inl (2,4),.inl (3,4),1,1,2⟩⟩

theorem audited : CappedCheck.check 2 2 data = true := by decide +kernel

theorem hidden : CappedCheck.hidden data l r = true := by decide +kernel

theorem compresses : Compressive A l r :=
  compressive (d := 2) (rows := data) (l := l) (r := r) (by decide +kernel)

theorem full_check : check 2 2 0 0 data l r full = true := by decide +kernel

theorem reduced_check : ∀ k, CappedCheck.check 2 2 (reduced k) = true ∧
    CappedCheck.hidden (reduced k) (0 : Fin 5) (1 : Fin 5) = true ∧
    check 2 2 0 0 (reduced k) (0 : Fin 5) (1 : Fin 5) (small k) = true := by
  intro k
  fin_cases k <;> decide +kernel

theorem picked (k : Fin 4) : table 2 (reduced k) = A ∘ pick k := by
  funext i
  fin_cases i <;> rfl

theorem shock_kept : ∀ k, pick k 0 = l ∧ pick k 1 = r := by decide +kernel

theorem full_minimax (B : ℝ) : (∃ g, HeatRisk 1 0 0 A l r g B) ↔ 1 ≤ B := by
  have he := (report audited hidden (by decide) (by decide) full_check (by decide +kernel)).2.2 B
  simpa only [A,show value 2 2 = 1 by norm_num [value],show value 2 0 = 0 by norm_num [value],
    show scoreOf full / 2 = 1 by norm_num [scoreOf,full,value]] using he

theorem reduced_minimax (k : Fin 4) (B : ℝ) :
    (∃ g, HeatRisk 1 0 0 (A ∘ pick k) 0 1 g B) ↔ 9/8 ≤ B := by
  obtain ⟨hc,hu,hh⟩ := reduced_check k
  have he := (report hc hu (by decide) (by decide) hh (show (0:ℤ) < 9 by decide)).2.2 B
  rw [picked] at he
  simpa only [show value 2 2 = 1 by norm_num [value],show value 2 0 = 0 by norm_num [value],
    show scoreOf (small k) / 2 = 9/8 by norm_num [scoreOf,small,value]] using he

theorem coverage : ∀ (k : Fin 4) (i : Fin 6), i.val ≠ k.val+2 → ∃ j, pick k j = i := by
  decide +kernel

theorem missed (f : Fin 3 → Fin 6) : ∃ k : Fin 4, ∀ i, (f i).val ≠ k.val+2 := by
  by_contra! h
  choose g hg using h
  have hinj : Function.Injective g := by
    intro x y he
    have h1 := hg x
    rw [he,hg y] at h1
    omega
  have hp := Fintype.card_le_of_injective g hinj
  simp at hp

theorem any_three (f : Fin 3 → Fin 6) (B : ℝ)
    (h : ∃ g, HeatRisk 1 0 0 (A ∘ ![l,r,f 0,f 1,f 2]) 0 1 g B) :
    9/8 ≤ B := by
  obtain ⟨k,hk⟩ := missed f
  choose a ha using fun i => coverage k _ (hk i)
  obtain ⟨g,hg⟩ := h
  apply (reduced_minimax k B).mp
  have he : (![l,r,f 0,f 1,f 2] : Fin 5 → Fin 6) = pick k ∘ ![0,1,a 0,a 1,a 2] := by
    funext z
    fin_cases z
    · exact (shock_kept k).1.symm
    · exact (shock_kept k).2.symm
    · exact (ha 0).symm
    · exact (ha 1).symm
    exact (ha 2).symm
  rw [he] at hg
  exact ⟨g,fun F hf hr => hg F hf (subreads ![0,1,a 0,a 1,a 2] hr)⟩

theorem sharp :
    Compressive A l r ∧ (∃ g, HeatRisk 1 0 0 A l r g 1) ∧
    ∀ f : Fin 3 → Fin 6, ¬ ∃ g, HeatRisk 1 0 0 (A ∘ ![l,r,f 0,f 1,f 2]) 0 1 g 1 := by
  refine ⟨compresses,(full_minimax 1).mpr le_rfl,fun f h => ?_⟩
  have he := any_three f 1 h
  norm_num at he

end Kasumi.Impact.Envelope.Blocking.Four
#print axioms Kasumi.Impact.Envelope.Blocking.Four.audited
#print axioms Kasumi.Impact.Envelope.Blocking.Four.hidden
#print axioms Kasumi.Impact.Envelope.Blocking.Four.compresses
#print axioms Kasumi.Impact.Envelope.Blocking.Four.full_check
#print axioms Kasumi.Impact.Envelope.Blocking.Four.reduced_check
#print axioms Kasumi.Impact.Envelope.Blocking.Four.picked
#print axioms Kasumi.Impact.Envelope.Blocking.Four.shock_kept
#print axioms Kasumi.Impact.Envelope.Blocking.Four.full_minimax
#print axioms Kasumi.Impact.Envelope.Blocking.Four.reduced_minimax
#print axioms Kasumi.Impact.Envelope.Blocking.Four.coverage
#print axioms Kasumi.Impact.Envelope.Blocking.Four.missed
#print axioms Kasumi.Impact.Envelope.Blocking.Four.any_three
#print axioms Kasumi.Impact.Envelope.Blocking.Four.sharp
