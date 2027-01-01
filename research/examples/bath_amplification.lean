import bath_cone
import bath_packet
import bath_diagnostic

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Kasumi.Release Filter
open scoped Topology

def clockK (A : ℝ → ℝ) (β : ℝ) (u : Flow) (t : ℝ) := rateK β A packet u (clip t)

variable {d : Branch} {A : ℝ → ℝ} {β : ℝ} {u v : Flow} {t y : ℝ}

theorem clock_cont (h : PacketRun d β A u) : Continuous (clockK A β u) :=
  h.solves.rate.comp_continuous (continuous_subtype_val.comp clipAt_cont) clipped

theorem clock_eq (A : ℝ → ℝ) (β : ℝ) (u : Flow) (ht : t ∈ slab) :
    clockK A β u t = rateK β A packet u t := by rw [clockK,unclip ht]

theorem interior_speed (hβ : β ∈ slab) (h : PacketRun d β A u)
    (ht : t ∈ slab) (hy : y ∈ Icc t (1-t)) :
    waterV u t y = pulse y + memoryB (clockK A β u) t*grad2 y +
      momentE (clockK A β u) t*192 := by
  let k := clockK A β u
  have hk : Continuous k := clock_cont h
  have hl := water_local hβ h (travelling_cont hk 1) (travelling_cont hk (-1))
    (travelling_zero k 1) (travelling_zero k (-1)) (fun x s hs => by
      simpa only [k,one_mul,clock_eq A β u hs] using
        travelling_path hk (a := 1) (.inl rfl) x s)
    (fun x s hs => by
      simpa only [k,neg_neg,neg_one_mul,← sub_eq_add_neg,clock_eq A β u hs] using
        travelling_path hk (a := -1) (.inr rfl) x s) ht hy
  rw [waterV,hl.1,hl.2,travelling_average]

theorem memory_curl (hβ : β ∈ slab) (h : PacketRun d β A u) :
    let y := 1+2*originX d
    deriv (sectionV u) (originX d) =
      (grad1 y + memoryB (clockK A β u) (1/16) * grad3 y)*2 := by
  let y := 1+2*originX d
  have hz := inside_packet d
  obtain ⟨h0,_,h2,_⟩ := jet_deriv y
  have hw : HasDerivAt (fun s : ℝ => 1+2*s) 2 (originX d) := by
    simpa using ((hasDerivAt_id' (originX d)).const_mul 2).const_add 1
  have hp := ((h0.add (h2.const_mul (memoryB (clockK A β u) (1/16)))).add_const
    (momentE (clockK A β u) (1/16)*192)).comp (originX d) hw
  have hc : ∀ᶠ s in 𝓝 (originX d), 1+2*s ∈ Ioo (0.87:ℝ) 0.925 :=
    hw.continuousAt.eventually (isOpen_Ioo.mem_nhds hz)
  apply HasDerivAt.deriv
  apply hp.congr_of_eventuallyEq
  filter_upwards [hc] with s hs
  exact interior_speed hβ h (show (1:ℝ)/16 ∈ slab by norm_num [slab])
    (y := 1+2*s) ⟨by linarith only [hs.1],by linarith only [hs.2]⟩

theorem clock_larger (hβ : β ∈ Ioc (0:ℝ) 1) (h : Experiment d β u)
    (c : Experiment d 0 v) (ht : t ∈ Ioc (0:ℝ) 1) :
    clockK (shockInput d) 0 v t < clockK (shockInput d) β u t := by
  have hs : t ∈ slab := ⟨ht.1.le,ht.2⟩
  have hr : β ∈ slab := ⟨hβ.1.le,hβ.2⟩
  have hp := (shockInput_pos d ht.1).trans_le (temp_range hr h hs).1
  rw [clock_eq _ _ _ hs,clock_eq _ _ _ hs,← show coeff d β u t = rateK β (shockInput d) packet u t from rfl,
    ← show coeff d 0 v t = rateK 0 (shockInput d) packet v t from rfl,actual_rate hr h hs,actual_rate (by norm_num [slab]) c hs]
  linarith only [mul_pos hβ.1 hp]

/-- At the water front every positive thermal feedback gain makes the
two one-sided vorticities strictly more negative than for frozen rates. -/
theorem stronger_curl (hβ : β ∈ Ioc (0:ℝ) 1) (h : Experiment d β u)
    (c : Experiment d 0 v) :
    let X := originX d
    let J₁ := Transmission.J water (contactP d)
    let s := deriv (sectionV u) X
    let r := deriv (sectionV v) X
    s < r ∧ s/J₁ < r/J₁ := by
  have hm := memory_lt (clock_cont h) (clock_cont c) (t := 1/16) (by norm_num)
    (fun _ hs => clock_larger hβ h c ⟨hs.1,by linarith only [hs.2]⟩)
  have hp : 0 < grad3 (1+2*originX d) := by
    unfold grad3
    linarith only [(inside_packet d).1]
  have hj := (Transmission.stretch_spec water (post (bracket d)).2.1.le).1.1
  suffices hs : deriv (sectionV u) (originX d) < deriv (sectionV v) (originX d) from
    ⟨hs,div_lt_div_of_pos_right hs hj⟩
  rw [memory_curl ⟨hβ.1.le,hβ.2⟩ h,memory_curl (by norm_num [slab]) c]
  linarith only [mul_lt_mul_of_pos_right hm hp]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.clock_cont
#print axioms Kasumi.Bath.clock_eq
#print axioms Kasumi.Bath.interior_speed
#print axioms Kasumi.Bath.memory_curl
#print axioms Kasumi.Bath.clock_larger
#print axioms Kasumi.Bath.stronger_curl
