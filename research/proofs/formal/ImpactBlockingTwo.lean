import ImpactBlockingLocal

/-! The thermometer pair allows P > 7 and T > 2 separately. Their conjunction
is impossible, but becomes possible upon dropping either of the two measurements.
The hidden point remains fixed. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Two
open Quadratic Set Receipt

def data : List Receipt.Row := [⟨17,0,0,1,1⟩,⟨1,9,64,7,7⟩]
def A := table 1 data
def l : Fin 2 := 0
def r : Fin 2 := 1

theorem audited : CappedCheck.check 1 1 data = true := by decide +kernel

theorem hidden : CappedCheck.hidden data l r = true := by decide +kernel

theorem compresses : Compressive A l r :=
  compressive (d := 1) (rows := data) (l := l) (r := r) (by decide +kernel)

theorem pressure : ∃ w, accepts 1 1 7 0 data l r w = true :=
  ⟨⟨2,75,15,1⟩,by decide +kernel⟩

theorem temperature : ∃ w, accepts 1 1 0 2 data l r w = true :=
  ⟨⟨2,51,9,5⟩,by decide +kernel⟩

def reject : Surd.Obstruction 2 := ⟨.inl (0,1),.inr false,.inr true,1,6,5⟩

theorem rejected : NoChart 1 1 7 2 data l r :=
  Surd.rejects (D := 1) (t := 1) (p := 7) (q := 2) (w := reject)
    (data := data) (l := l) (r := r) (by decide +kernel) hidden

def point : Fin 2 → ℝ × Quote := ![(88,(10,3)),(19,(8,3))]

theorem one_point (i : Fin 2) :
    Strict (sensor 1 1 0 7 2 (fun _ : Fin 1 => A i)) (point i).1 := by
  refine ⟨(point i).2,?_⟩
  rintro (⟨j,_|_⟩|(_|_)) <;> fin_cases i <;>
    norm_num [point,sensor,threshold,eval,Quadratic.lower,Quadratic.upper,normSq,supportPlane,
      A,table,data,reading,value,List.get]

theorem reduced (i : Fin 2) : Possible 1 1 0 7 2 (fun _ : Fin 1 => A i) := by
  have hc : FitsTable 1 (fun _ : Fin 1 => A i) := by
    refine ⟨fun _ => ?_,fun j k hj => (hj (Subsingleton.elim j k)).elim⟩
    fin_cases i <;> norm_num [A,table,data,reading,value,List.get]
  have hn : pair 1 0 ∉ range (site ∘ (fun _ : Fin 1 => A i)) := by
    rintro ⟨_,h⟩
    have h0 := congrArg (fun x : Plane => x 0) h
    have h1 := congrArg (fun x : Plane => x 1) h
    fin_cases i <;> norm_num [site,A,table,data,reading,value,List.get,fst,snd] at h0 h1
  exact (realization one_pos (by norm_num) (by norm_num) hc hn).mpr ⟨_,one_point i⟩

theorem necessary : ¬ Small 1 1 1 7 2 data l r := by
  apply lower_bound hidden
  intro f
  obtain ⟨F,hF,hr⟩ := reduced (f 0)
  have hx : target A l r = pair 1 0 := by
    norm_num [target,A,l,r,table,data,reading,value,List.get]
  refine ⟨F,?_,?_⟩
  · change screened (value 1 1) (target A l r) (value 1 7) (value 1 2) F
    rw [hx]
    norm_num [value]
    exact hF
  intro i
  rw [Subsingleton.elim i 0]
  exact hr 0

theorem sharp :
    Compressive A l r ∧ Small 2 1 1 7 2 data l r ∧ ¬ Small 1 1 1 7 2 data l r :=
  ⟨compresses,(sparse_two audited hidden (by decide) (by decide) pressure temperature).mpr
    rejected,necessary⟩

end Kasumi.Impact.Envelope.Blocking.Two
#print axioms Kasumi.Impact.Envelope.Blocking.Two.audited
#print axioms Kasumi.Impact.Envelope.Blocking.Two.hidden
#print axioms Kasumi.Impact.Envelope.Blocking.Two.compresses
#print axioms Kasumi.Impact.Envelope.Blocking.Two.pressure
#print axioms Kasumi.Impact.Envelope.Blocking.Two.temperature
#print axioms Kasumi.Impact.Envelope.Blocking.Two.rejected
#print axioms Kasumi.Impact.Envelope.Blocking.Two.one_point
#print axioms Kasumi.Impact.Envelope.Blocking.Two.reduced
#print axioms Kasumi.Impact.Envelope.Blocking.Two.necessary
#print axioms Kasumi.Impact.Envelope.Blocking.Two.sharp
