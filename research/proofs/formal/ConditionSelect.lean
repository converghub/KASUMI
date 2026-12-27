import ConditionDuel

/-! Two linear passes recover an exact support for interval-valued observations. Ties can select the same original observation twice. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {J K : Box ℚ} {l u : ℝ} {B : ℕ → Box ℚ} {right : Bool}

variable {f g b : Band} {d : Ordering}

theorem support_band (hb : AntitoneOn (E b.p) {x | Fits L x})
    (hl : Dominates L I false f b) (hu : Dominates L I true g b)
    (hx : Legal L [f,g] I x) : Holds b x := by
  obtain ⟨hm,hx,h⟩ := hx
  have hf := h f List.mem_cons_self
  have hg := h g (by simp)
  obtain ⟨y,hy,he⟩ := hl x ⟨hm,hx,by simp [hf]⟩
  obtain ⟨z,hz,hd⟩ := hu x ⟨hm,hx,by simp [hg]⟩
  have hv := hy.2.2 b List.mem_cons_self
  have hw := hz.2.2 b List.mem_cons_self
  exact ⟨hw.1.trans (hb hx hz.2.1 hd),(hb hy.2.1 hx he).trans hv.2⟩

variable {ι : Type} {U : List ι} (L : System n) (I : Box ℚ) (hi : 0≤I.1) (F : ι → Band)

def carriers : List ι → List ι
  | [] => []
  | u::us =>
    [reduceList L I hi F false u us,reduceList L I hi F true u us]

theorem carrier_size (U : List ι) : (carriers L I hi F U).length≤2 := by
  cases U <;> simp [carriers]

theorem carrier_membership (U : List ι) : carriers L I hi F U⊆U := by
  cases U with
  | nil => simp [carriers]
  | cons u us =>
    intro x hx
    rw [carriers] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact (reduce_list L I hi F false u us).1
    exact (reduce_list L I hi F true u us).1

theorem carrier_support (hw : RightWay L (U.map F)) (x : ℝ) :
    Legal L (U.map F) I x ↔ Legal L ((carriers L I hi F U).map F) I x := by
  constructor
  · rintro ⟨hx,hh,h⟩
    exact ⟨hx,hh,fun b hb => h b (List.map_subset F (carrier_membership L I hi F U) hb)⟩
  cases U with
  | nil => exact fun h => h
  | cons u us =>
    intro hx
    refine ⟨hx.1,hx.2.1,fun b hb => ?_⟩
    apply support_band (hw b hb) _ _ (f:=F (reduceList L I hi F false u us))
      (g:=F (reduceList L I hi F true u us)) hx
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
      exact (reduce_list L I hi F false u us).2 v hv
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    exact (reduce_list L I hi F true u us).2 v hv

end Kasumi.Condition
#print axioms Kasumi.Condition.support_band
#print axioms Kasumi.Condition.carrier_size
#print axioms Kasumi.Condition.carrier_membership
#print axioms Kasumi.Condition.carrier_support
