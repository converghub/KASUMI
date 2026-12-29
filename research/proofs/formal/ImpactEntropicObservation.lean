import ImpactEntropicStation

/-! The enhanced primary datum is useful for a lower bound.
For the constructive direction, one scalar entropy test together
with the prescribed setup and masked recording suffices to reproduce
it on all trials. The factorization uses a choice of a realization,
without imposing an algorithm for the inverse problem. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Coupled Film Echo Real

structure Readout where
  shot : Shot
  setup : Setup
  liquid : Fluid
  solid : Solid.Material
  depth : ℝ
  f : ℝ → ℝ
  g : ℝ → ℝ
  capture : Capture
  entropy : ℝ

def readout (m : Trial) : Readout :=
  ⟨m.o,m.d,m.S.liquid,m.S.solid,m.S.depth,m.S.f,m.S.g,record m.d m.u,
    Solution.production m.d m.u (probe m.u) 0⟩

variable {m n : Trial}

theorem align_readout (h : readout m = readout n) :
    Aligned m.d m.o m.a n.a m.u n.u := by
  have ho : m.o = n.o := congrArg Readout.shot h
  have hd : m.d = n.d := congrArg Readout.setup h
  have hr : record m.d m.u = record n.d n.u := congrArg Readout.capture h
  rw [←hd] at hr
  exact ⟨m.fit,ho.symm ▸ n.fit,m.gas,ho.symm ▸ n.gas,
    congrArg Readout.liquid h,congrArg Readout.solid h,congrArg Readout.depth h,
    congrArg Readout.f h,congrArg Readout.g h,box_from_capture hr,
    m.oriented,n.oriented,m.thermal⟩

theorem readout_iff : readout m = readout n ↔ observed m = observed n := by
  constructor
  · intro h
    have q := align_readout h
    have ho : m.o = n.o := congrArg Readout.shot h
    have hd : m.d = n.d := congrArg Readout.setup h
    have hr : record m.d m.u = record n.d n.u := congrArg Readout.capture h
    have ht : m.S.arrive = n.S.arrive := congrArg Capture.arrival hr
    have hp : Solution.production m.d m.u (probe m.u) 0 =
        Solution.production n.d n.u (probe n.u) 0 := congrArg Readout.entropy h
    rw [←hd] at hr hp
    rw [observed,observed,←ho,←hd,datum_iff q]
    exact (q.capture_iff.mp hr).imp_right fun hm =>
      ⟨hm,(full_test q ht).mp ((probe_equivalent q ht).mp hp)⟩
  intro h
  have q := align_data h
  have ho : m.o = n.o := congrArg Datum.shot h
  have hd : m.d = n.d := congrArg Datum.setup h
  have hr : record m.d m.u = record n.d n.u := congrArg Datum.capture h
  have hp : Solution.production m.d m.u = Solution.production n.d n.u :=
    congrArg Datum.production h
  rw [readout,readout,hr,hp,q.shared.probe_eq,ho,hd,q.liquid,q.solid,q.depth,q.signal,q.rest]

theorem reduce_rule {α : Type} [Nonempty α] (Q : Datum → α) :
    ∃ P : Readout → α, ∀ m : Trial, P (readout m) = Q (observed m) := by
  classical
  let choose (r : Readout) (h : ∃ t : Trial, readout t = r) := Q (observed (Classical.choose h))
  refine ⟨fun r => if h : ∃ t : Trial, readout t = r then choose r h
      else Classical.arbitrary α,fun m => ?_⟩
  have he : ∃ t : Trial, readout t = readout m := ⟨m,rfl⟩
  simp only [dif_pos he]
  exact congrArg Q (readout_iff.mp (Classical.choose_spec he))

theorem reduced_guarantee (j i : Bool) (ε : ℝ) :
    ∃ P : Readout → ℝ → ℝ, ∀ m : Trial, ∀ z, |z-atStation j i m| ≤ ε →
      covers (exp ε) (P (readout m) z) (isolated m) := by
  obtain ⟨Q,h⟩ := thermometer_guarantee Set.univ ε
  obtain ⟨P,hP⟩ := reduce_rule Q
  rw [station_sensor]
  exact ⟨P,fun m z hz => by rw [hP]; exact h m (Set.mem_univ _) z hz⟩

theorem reduced_decoding (j i : Bool) {ε : ℝ} (he : ε < 1) :
    ∃ P : Readout → ℝ → Option Trial, ∀ m : Trial, ∀ z, |z-switchAt j i m| ≤ ε →
      P (readout m) z = some m := by
  obtain ⟨Q,h⟩ := (bit_threshold (D := Set.univ)).mpr (.inl he)
  obtain ⟨P,hP⟩ := reduce_rule Q
  rw [station_switch]
  exact ⟨P,fun m z hz => by rw [hP]; exact h m (Set.mem_univ _) z hz⟩

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.align_readout
#print axioms Kasumi.Impact.Entropic.readout_iff
#print axioms Kasumi.Impact.Entropic.reduce_rule
#print axioms Kasumi.Impact.Entropic.reduced_guarantee
#print axioms Kasumi.Impact.Entropic.reduced_decoding
