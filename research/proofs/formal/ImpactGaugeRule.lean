import ImpactGaugeTest

/-! Exact reduction before any radical is rounded. A deferred threshold
remains in the logical conjunction. A failed evaluation can always enter
this case without changing the feasible set. -/
noncomputable section
namespace Kasumi.Impact.Gauge
open Set Echo

inductive Rule where
  | pass
  | reject
  | bound (above : Bool) (cut : Cut)
  | defer (t : Test)

def accepts (o : Shot) (g : ℝ) : Rule → Prop
  | .pass => True
  | .reject => False
  | .bound above c => if above then value c ≤ g else g ≤ value c
  | .defer t => 0 ≤ score o t g

def greater (b : Bool) : Rule := if b then .pass else .reject
def smaller (b : Bool) : Rule := if b then .reject else .pass

def compressionRule (o : Shot) (t : Test) (hx : o.d < t.x) : Rule :=
  if 0 ≤ key o t.load t.x 1 then greater t.above
  else if key o t.load t.x o.G < 0 then smaller t.above
  else if t.above = false ∧ key o t.load t.x o.G ≤ 0 then .pass
  else .bound t.above (compressCut o t.load t.x hx)

def classify (o : Shot) (t : Test) : Rule :=
  let b := t.load.C + t.load.B*o.d
  if t.x ≤ 0 then greater t.above
  else if t.x ≤ o.d ∧ o.Z^2 ≤ b then
    if t.x < o.d ∨ o.Z^2 < b then greater t.above else .pass
  else if o.d ≤ t.x ∧ b ≤ o.Z^2 then
    if o.d < t.x ∨ b < o.Z^2 then smaller t.above else .pass
  else if h : o.d < t.x then compressionRule o t h
  else .defer t

variable {o : Shot} {a : Fluid} {t : Test} {x : ℝ}

theorem greater_iff (h : t.x < (incident o a).star t.load) :
    accepts o a.g.γ (greater t.above) ↔ meets o a t := by
  cases he : t.above <;> simp [greater,accepts,meets,he,h.le,not_le.mpr h]

theorem smaller_iff (h : (incident o a).star t.load < t.x) :
    accepts o a.g.γ (smaller t.above) ↔ meets o a t := by
  cases he : t.above <;> simp [smaller,accepts,meets,he,h.le,not_le.mpr h]

theorem equal_iff (h : (incident o a).star t.load = t.x) :
    accepts o a.g.γ .pass ↔ meets o a t := by simp [accepts,meets,h]

theorem compression_endpoints (ha : Fits o a) (hx : o.d < t.x) :
    (0 ≤ key o t.load t.x 1 → t.x < (incident o a).star t.load) ∧
    (key o t.load t.x o.G < 0 → (incident o a).star t.load < t.x) ∧
    (key o t.load t.x o.G ≤ 0 → (incident o a).star t.load ≤ t.x) := by
  have hm := margin_strict t.load hx
  have h₁ := compression_sign t.load hx.le le_rfl
  have h₂ := compression_sign t.load hx.le o.G_gt.le
  have h := hm.monotoneOn a.g.exponent.le o.G_gt.le ha.allowed.2.1
  have hp := o.rise.trans hx
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · have hs := (h₁.2.mpr e).trans_lt (hm (show (1:ℝ) ∈ Ici 1 from le_refl (1:ℝ)) a.g.exponent.le a.g.exponent)
    exact lt_of_not_ge (fun k => not_le.mpr hs ((pressure_le_iff ha t.load hp).mp k))
  · have hs := h.trans_lt ((sign_strict h₂).1.mpr e)
    exact lt_of_not_ge (fun k => not_le.mpr hs ((pressure_ge_iff ha t.load hp).mp k))
  · exact (pressure_le_iff ha t.load hp).mpr (h.trans (h₂.1.mpr e))

theorem compression_rule (ha : Fits o a) (hx : o.d < t.x) :
    accepts o a.g.γ (compressionRule o t hx) ↔ meets o a t := by
  obtain ⟨h₁,h₂,h₃⟩ := compression_endpoints ha hx
  rw [compressionRule]
  split
  next h => exact greater_iff (h₁ h)
  split
  next h => exact smaller_iff (h₂ h)
  next h =>
    split
    next e => simp [accepts,meets,e.1,h₃ e.2]
    next =>
      have hp := speeds_order t.load hx o.G_gt.le (le_of_not_gt h)
      have hc := compress_cut ha hx hp
      cases hb : t.above
      · simpa [accepts,meets,hb] using hc.2.1.symm
      · simpa [accepts,meets,hb] using hc.1.symm

theorem classify_iff (ha : Fits o a) (t : Test) :
    accepts o a.g.γ (classify o t) ↔ meets o a t := by
  obtain ⟨hl,hr⟩ := pressure_branch ha t.load
  unfold classify
  dsimp only
  split
  next h => exact greater_iff (nonpositive_level o t.load a h)
  split
  next h =>
    have he := hl.mpr h.2
    split
    next k =>
      apply greater_iff
      rcases k with k|k
      · exact k.trans_le he
      · exact h.1.trans_lt (lt_of_not_ge fun f => not_le.mpr k (hr.mp f))
    next k =>
      push_neg at k
      exact equal_iff (le_antisymm ((hr.mpr k.2).trans k.1) (h.1.trans he))
  split
  next h =>
    have he := hr.mpr h.2
    split
    next k =>
      apply smaller_iff
      rcases k with k|k
      · exact he.trans_lt k
      · exact lt_of_not_ge (fun f => not_le.mpr k (hl.mp (h.1.trans f)))
    next k =>
      push_neg at k
      exact equal_iff (le_antisymm (he.trans h.1) (k.1.trans (hl.mpr k.2)))
  split
  next h => exact compression_rule ha h
  next => exact (meets_iff ha t).symm

def decideRule (o : Shot) (available : Test → Bool) (t : Test) :=
  if available t then classify o t else Rule.defer t

theorem decide_rule (o : Shot) (available : Test → Bool) (t : Test) {g : ℝ} (hg : g ∈ o.allowed) :
    accepts o g (decideRule o available t) ↔ 0 ≤ score o t g := by
  rw [decideRule]
  split
  · exact (classify_iff (Shot.fits hg) t).trans (meets_iff (Shot.fits hg) t)
  · exact Iff.rfl

theorem active_cut {L : Load} (hx : o.d < x)
    (h₁ : key o L x 1 < 0) (h₂ : 0 ≤ key o L x o.G) :
    let c := value (compressCut o L x hx)
    1 < c ∧ c ≤ o.G ∧ (c = o.G ↔ key o L x o.G = 0) := by
  intro c
  have hp := speeds_order L hx o.G_gt.le h₂
  have hl := (sign_strict (compression_sign L hx.le le_rfl)).1.mpr h₁
  have hr := compression_sign L hx.le o.G_gt.le
  have hm := cut_margin hx hp o.G_gt.le
  refine ⟨sub_neg.mp ((sign_strict (cut_margin hx hp le_rfl)).1.mp hl),
    sub_nonneg.mp (hm.2.mp (hr.2.mpr h₂)),?_⟩
  rw [←sign_zero hr,sign_zero hm,sub_eq_zero,eq_comm]

end Kasumi.Impact.Gauge
#print axioms Kasumi.Impact.Gauge.greater_iff
#print axioms Kasumi.Impact.Gauge.smaller_iff
#print axioms Kasumi.Impact.Gauge.equal_iff
#print axioms Kasumi.Impact.Gauge.compression_endpoints
#print axioms Kasumi.Impact.Gauge.compression_rule
#print axioms Kasumi.Impact.Gauge.classify_iff
#print axioms Kasumi.Impact.Gauge.decide_rule
#print axioms Kasumi.Impact.Gauge.active_cut
