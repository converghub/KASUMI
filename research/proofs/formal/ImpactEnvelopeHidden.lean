import ImpactEnvelopeEnds

/-! Jointly sharp pressure, temperature and energy at the unsampled isentropic point. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Filter Set
open scoped Topology RealInnerProductSpace


variable (e : Ends) {u P T : ℝ} {F : Plane → ℝ}

def CompatibleJet (u P T : ℝ) := 0 < P ∧ 0 < T ∧ lower e < u ∧
  u - P*(e.L 0-e.R 0) < e.up e.L ∧ u + T*(e.R 1-e.L 1) < e.down e.R

theorem jet_window :
    (slope P T ∈ cone ∧ Slices (port e) (localLaw e) (corner e) u (slope P T)) ↔
    CompatibleJet e u P T := by
  rw [slope_mem]
  have a : slope P T (e.L-corner e) = -(P*(e.L 0-e.R 0)) := by
    rw [slope_apply,PiLp.sub_apply,PiLp.sub_apply,corner,fst,snd]
    ring
  have b : slope P T (e.R-corner e) = T*(e.R 1-e.L 1) := by
    rw [slope_apply,PiLp.sub_apply,PiLp.sub_apply,corner,fst,snd]
    ring
  simp only [Slices,Bool.forall_bool,port,localLaw,Bool.false_eq_true,if_false,if_true,
    a,b,←sub_eq_add_neg, CompatibleJet,lower,max_lt_iff]
  tauto

theorem prescribe (h : CompatibleJet e u P T) :
    ∃ F, Good cone F ∧ Matches e F ∧ F (corner e) = u ∧
      fderiv ℝ F (corner e) = slope P T := by
  obtain ⟨a,b⟩ := (jet_window e).mpr h
  obtain ⟨F,hF,he,hs⟩ := add_jet cone_open cone_convex (end_data e).1 (end_data e).2 a b
  exact ⟨F,hF,(matches_iff e F).mpr he,hs⟩

def Stable (F : Plane → ℝ) := ∀ x ∈ positive, GoodAt cone F x

theorem hidden_jet (hf : Stable F) (h : Matches e F) :
    CompatibleJet e (F (corner e)) (pval F (corner e)) (tval F (corner e)) := by
  have H := jet_bounds positive_convex (port_positive e) (corner_positive e) (outside e)
    hf ((matches_iff e F).mp h)
  apply (jet_window e).mp
  have hg : fderiv ℝ F (corner e) = slope (pval F (corner e)) (tval F (corner e)) :=
    slope_full _
  rw [←hg]
  exact ⟨(hf _ (corner_positive e)).gradient,H⟩

theorem joint_window :
    (∃ F, Stable F ∧ Matches e F ∧ F (corner e) = u ∧
      fderiv ℝ F (corner e) = slope P T) ↔ CompatibleJet e u P T := by
  constructor
  · rintro ⟨F,hF,he,rfl,hg⟩
    have h := hidden_jet e hF he
    simpa [pval,tval,hg,slope_apply,fst,snd] using h
  · intro h
    obtain ⟨F,hF,he,hs⟩ := prescribe e h
    exact ⟨F,fun y _ => hF y,he,hs⟩

theorem may_choose (h : u ∈ Ioo (lower e) (e.down e.R)) :
    ∃ P T, CompatibleJet e u P T := by
  have a := sub_pos.mpr e.compression
  have b := sub_pos.mpr e.entropy
  have hp : 0 < max 0 (u - e.up e.L) + 1 := by
    linarith [le_max_left (0 : ℝ) (u - e.up e.L)]
  have ht := sub_pos.mpr h.2
  refine ⟨(max 0 (u - e.up e.L) + 1)/(e.L 0-e.R 0),
    ((e.down e.R-u)/2)/(e.R 1-e.L 1), div_pos hp a, by positivity, h.1, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ a.ne']
    linarith [le_max_right (0 : ℝ) (u - e.up e.L)]
  · rw [div_mul_cancel₀ _ b.ne']
    linarith

theorem realize (h : u ∈ Ioo (lower e) (e.down e.R)) :
    ∃ F, Good cone F ∧ Matches e F ∧ F (corner e) = u := by
  obtain ⟨P,T,hpt⟩ := may_choose e h
  obtain ⟨F,hF,he,hs,_⟩ := prescribe e hpt
  exact ⟨F,hF,he,hs⟩

theorem hidden_bounds (hf : Stable F) (h : Matches e F) :
    F (corner e) ∈ Ioo (lower e) (e.down e.R) := by
  obtain ⟨_,ht,hl,_,hr⟩ := hidden_jet e hf h
  exact ⟨hl, by linarith [mul_pos ht (sub_pos.mpr e.entropy)]⟩

theorem hidden_range :
    (∃ F, Stable F ∧ Matches e F ∧ F (corner e) = u) ↔
    u ∈ Ioo (lower e) (e.down e.R) := by
  constructor
  · rintro ⟨F,hf,h,rfl⟩
    exact hidden_bounds e hf h
  · intro h
    obtain ⟨F,hf,he,hu⟩ := realize e h
    exact ⟨F,fun y _ => hf y,he,hu⟩

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.jet_window
#print axioms Kasumi.Impact.Envelope.prescribe
#print axioms Kasumi.Impact.Envelope.hidden_jet
#print axioms Kasumi.Impact.Envelope.joint_window
#print axioms Kasumi.Impact.Envelope.may_choose
#print axioms Kasumi.Impact.Envelope.realize
#print axioms Kasumi.Impact.Envelope.hidden_bounds
#print axioms Kasumi.Impact.Envelope.hidden_range
