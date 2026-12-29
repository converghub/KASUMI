import ImpactEntropicRisk
import ImpactEntropicThermal

/-! An auxiliary reading of the downstream log-temperature restores
a uniform multiplicative heat guarantee on the whole family.
In contrast, exact recovery requires disjoint error intervals
for every distinct pair sharing the primary data. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Film Echo Real Set

def logTemperature (m : Trial) := log (hot m.o m.a)

variable {D : Set Trial} {m n : Trial} {X : Trial → ℝ} {ε K : ℝ}

theorem log_policy (hk : 0 < K) :
    (∃ Q, factor D X isolated ε K Q) ↔
      ∀ m n, meets D X ε m n → |log (isolated m)-log (isolated n)| ≤ 2*log K := by
  rw [relative_policy hk]
  have eq (m n : Trial) :
      isolated n ≤ K^2*isolated m ↔ log (isolated n)-log (isolated m) ≤ 2*log K := by
    have hp := isolated_positive m
    rw [←log_le_log_iff (isolated_positive n) (mul_pos (sq_pos_of_pos hk) hp),
      log_mul (sq_pos_of_pos hk).ne' hp.ne',sq,log_mul hk.ne' hk.ne']
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro h m n hm
    exact abs_le.mpr ⟨by linarith only [(eq m n).mp (h m n hm)],
      (eq n m).mp (h n m (meets_reverse hm))⟩
  intro h m n hm
  exact (eq m n).mpr (abs_le.mp (h n m (meets_reverse hm))).2

theorem isolated_contrast (h : observed m = observed n) :
    log (isolated m)-log (isolated n) =
      log (m.a.heat m.o.d)-log (n.a.heat m.o.d) := by
  have hd : m.d = n.d := congrArg Datum.setup h
  have q := align_data h
  have hw := early_weight q.first q.gas m.u
  rw [isolated,isolated,←hd,early_heat q.first q.gas,early_heat q.second q.other,
    ←q.shared.start,←early_same q.shared,log_mul hw.ne' (m.a.heat_pos m.o.rise).ne',
    log_mul hw.ne' (n.a.heat_pos m.o.rise).ne']
  ring

theorem thermometer_contrast (h : observed m = observed n) (hne : m ≠ n) :
    let t := |logTemperature m-logTemperature n|
    let s := |log (isolated m)-log (isolated n)|
    t + |m.a.g.γ-n.a.g.γ| * log m.o.r < 2*s ∧ s < t := by
  have ho : m.o = n.o := congrArg Datum.shot h
  have e : m.a ≠ n.a := hne ∘ same_trial h
  dsimp only
  rw [isolated_contrast h,logTemperature,logTemperature,←ho]
  exact collision_bounds (align_data h).second m.fit e.symm (observed_production h).symm

theorem thermometer_guarantee (D : Set Trial) (ε : ℝ) :
    ∃ Q, factor D logTemperature isolated ε (exp ε) Q := by
  rw [log_policy (exp_pos ε),log_exp]
  intro m n h
  apply le_trans _ h.2.2.2
  by_cases hn : m = n
  · subst n
    exact le_of_eq (by rw [sub_self,sub_self])
  exact (thermometer_contrast h.2.2.1 hn).2.le

theorem thermometer_obstruction (hk : 0 < K)
    (hQ : ∃ Q, factor D X isolated ε K Q)
    (h : meets D X ε m n) (hne : m ≠ n) :
    |logTemperature m-logTemperature n| + |m.a.g.γ-n.a.g.γ| * log m.o.r < 4*log K := by
  have he := (log_policy hk).mp hQ _ _ h
  have hl := (thermometer_contrast h.2.2.1 hne).1
  linarith only [he,hl]

theorem thermometer_exact (D : Set Trial) :
    ∃ Q, fiveRules D logTemperature ones 0 0 Q := by
  rw [five_exact]
  intro m n h
  by_contra he
  have ht := (thermometer_contrast h.2.2.1 he).2
  linarith only [ht,abs_nonneg (log (isolated m)-log (isolated n)),h.2.2.2]

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.log_policy
#print axioms Kasumi.Impact.Entropic.isolated_contrast
#print axioms Kasumi.Impact.Entropic.thermometer_contrast
#print axioms Kasumi.Impact.Entropic.thermometer_guarantee
#print axioms Kasumi.Impact.Entropic.thermometer_obstruction
#print axioms Kasumi.Impact.Entropic.thermometer_exact
