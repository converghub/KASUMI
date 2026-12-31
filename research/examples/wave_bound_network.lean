import wave_bound_carriers

/-! The complete-graph moments reduce the power to two strength-dependent speeds.
All occurrences of the laboratory translation cancel before any estimate. -/

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

namespace Network
open General.Axial

noncomputable def stream (q : Shock.Strength) (Y Z : ℝ) (c : Bool) (p : X) :=
  Shock.velocityScale q c * (Shock.profile q Y Z).a p

theorem card : Fintype.card Species = 11 := by
  norm_num [Species,Hidden.I,Fintype.card_prod,Fintype.card_sum]

variable (q : Shock.Strength) (M Y Z b a : ℝ) (c : Bool) (p : X)

theorem first :
    (∑ i, speed (Onset.seed q M Y Z b a) c p i) =
      11*M + stream q Y Z c p - 3*q.Q := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_unique]
  change M-q.Q+stream q Y Z c p + ((M-q.Q)+(M-q.Q)) +
    (∑ i, (Hidden.mix b a M i).v p 0) = _
  rw [(moments b a M p).1]
  ring

theorem second :
    (∑ i, (speed (Onset.seed q M Y Z b a) c p i)^2) =
      (M-q.Q+stream q Y Z c p)^2 + 2*(M-q.Q)^2 + 8*M^2 + 4*(b^2+a^2)*(p 2)^2 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_unique]
  change (M-q.Q+stream q Y Z c p)^2 + ((M-q.Q)^2+(M-q.Q)^2) +
    (∑ i, ((Hidden.mix b a M i).v p 0)^2) = _
  rw [(moments b a M p).2]
  ring

theorem power_identity :
    power (speed (Onset.seed q M Y Z b a) c p) (Onset.weight p) =
      2*(stream q Y Z c p)^2 + 8*(stream q Y Z c p - q.Q)^2 + 16*q.Q^2 +
        44*(b^2+a^2)*(p 2)^2 := by
  rw [power_eq,first,second,card]
  norm_num [Onset.weight]
  ring

theorem load_identity (i : Species) :
    load Onset.weight (Onset.seed q M Y Z b a) c i p =
      stream q Y Z c p - 3*q.Q - 11*(speed (Onset.seed q M Y Z b a) c p i - M) := by
  simp only [load,force,Onset.weight,one_mul,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,card,first]
  push_cast
  ring

end Network

end Kasumi.Drive.Bound

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

namespace Budget

def difference (u v : Budget) : Budget := ⟨max u.value v.value,u.slope+v.slope⟩

end Budget

namespace Good

theorem count (R : ℚ) (n : ℕ) : Good R (fun _ => (n : ℝ)) (fixed n) :=
  number (by simp)

theorem difference {R : ℚ} {u v : Budget} {f g : ℝ → ℝ} (hf : Good R f u) (hg : Good R g v)
    (hp : ∀ x ∈ strengths R, 0 ≤ f x) (hq : ∀ x ∈ strengths R, 0 ≤ g x) :
    Good R (fun x => f x - g x) (u.difference v) := by
  have h := hf.sub hg
  refine ⟨(hf.joinL v).size,h.gain,?_,h.rate⟩
  intro x hx
  rw [Real.norm_eq_abs,abs_sub_le_iff]
  have hs := (hf.joinL v).mag x hx
  have ht := (hg.joinR u).mag x hx
  rw [Real.norm_of_nonneg (hp _ hx)] at hs
  rw [Real.norm_of_nonneg (hq _ hx)] at ht
  exact ⟨(sub_le_self _ (hq _ hx)).trans hs,(sub_le_self _ (hp _ hx)).trans ht⟩

end Good

namespace Network
open General.Axial

def streamCap (R A E : ℚ) : Budget := (waveCap R).times (Gas.profileCap A E)

def slipCap (R A E : ℚ) : Budget := (streamCap R A E).difference (waveCap R)

def relativeCap (R A E : ℚ) : Budget :=
  (slipCap R A E).join ((waveCap R).join ((fixed R).times (fixed R)))

def speedCap (R A E : ℚ) : Budget := (relativeCap R A E).plus (fixed R)

def loadCap (R A E : ℚ) : Budget :=
  ((streamCap R A E).difference ((fixed 3).times (waveCap R))).plus
    ((fixed 11).times (relativeCap R A E))

def heatCap (R A E : ℚ) : Budget :=
  let flow := (fixed 2).times (streamCap R A E).square
  let jump := (fixed 8).times (slipCap R A E).square
  let move := (fixed 16).times (waveCap R).square
  let shear := ((fixed 44).times ((fixed R).square.plus (fixed R).square)).times (fixed R).square
  ((flow.plus jump).plus move).plus shear

variable {R A E : ℚ} {M Y Z b a : ℝ} {p : X}

theorem stream_good (h : Point R A E M Y Z b a p) (c : Bool) :
    Good R (fun x => stream (wave x) Y Z c p) (streamCap R A E) :=
  (Gas.velocityScale h.wide c).mul (Gas.profile h)

theorem stream_nonneg (q : Shock.Strength) (Y Z : ℝ) (c : Bool) (p : X) :
    0 ≤ stream q Y Z c p := by
  apply mul_nonneg _ ((Shock.profile q Y Z).pos p).le
  cases c
  · exact q.Q_pos.le
  · exact div_nonneg q.Q_pos.le q.R_pos.le

theorem slip (h : Point R A E M Y Z b a p) (c : Bool) :
    Good R (fun x => stream (wave x) Y Z c p - (wave x).Q) (slipCap R A E) :=
  (stream_good h c).difference (strength h.wide) (fun _ _ => stream_nonneg _ _ _ _ _)
    (fun x _ => (wave x).Q_pos.le)

theorem relative (h : Point R A E M Y Z b a p) (c : Bool) (i : Species) :
    Good R (fun x => speed (Onset.seed (wave x) M Y Z b a) c p i - M)
      (relativeCap R A E) := by
  rcases i with ((_ | i) | i)
  · refine ((slip h c).joinL _).congr ?_
    intro x _
    change _ = M-(wave x).Q+stream (wave x) Y Z c p-M
    ring
  · refine (((strength h.wide).neg.joinL _).joinR _).congr ?_
    intro x _
    change _ = M-(wave x).Q-M
    ring
  · have hk : Good R (fun _ => Hidden.slope b a i) (fixed R) := Good.number (Shears.slope h i)
    refine (((hk.mul (Good.number (h.coord 2))).joinR _).joinR _).congr ?_
    intro x _
    change _ = M+Hidden.slope b a i*p 2-M
    ring

theorem absolute (h : Point R A E M Y Z b a p) (c : Bool) (i : Species) :
    Good R (fun x => speed (Onset.seed (wave x) M Y Z b a) c p i)
      (speedCap R A E) :=
  ((relative h c i).add (Good.number h.m)).congr fun _ _ => sub_add_cancel _ _

theorem load_good (h : Point R A E M Y Z b a p) (c : Bool) (i : Species) :
    Good R (fun x => load Onset.weight (Onset.seed (wave x) M Y Z b a) c i p)
      (loadCap R A E) := by
  have ht := (Good.count R 3).mul (strength h.wide)
  have hv := (stream_good h c).difference ht (fun _ _ => stream_nonneg _ _ _ _ _)
    (fun x _ => mul_nonneg (by norm_num) (wave x).Q_pos.le)
  refine (hv.sub ((Good.count R 11).mul (relative h c i))).congr ?_
  intro x _
  exact (load_identity _ _ _ _ _ _ _ _ _).symm

theorem heat (h : Point R A E M Y Z b a p) (c : Bool) :
    Good R (fun x => power (speed (Onset.seed (wave x) M Y Z b a) c p) (Onset.weight p))
      (heatCap R A E) := by
  have flow := (Good.count R 2).mul (stream_good h c).sq
  have jump := (Good.count R 8).mul (slip h c).sq
  have move := (Good.count R 16).mul (strength h.wide).sq
  have shear := ((Good.count R 44).mul
    ((Good.number h.left).sq.add (Good.number h.right).sq)).mul (Good.number (h.coord 2)).sq
  refine (((flow.add jump).add move).add shear).congr ?_
  intro x _
  exact (power_identity _ _ _ _ _ _ _ _).symm

theorem source_good (h : Point R A E M Y Z b a p) (c : Bool) (i : Species) :
    Good R (fun x => source Onset.weight receiver (Onset.seed (wave x) M Y Z b a) c i p)
      (heatCap R A E) :=
  (heat h c).whenTrue (i = receiver)

end Network

end Kasumi.Drive.Bound

/-! Energy after applying the sheet correction and the active transfer.
The arctangent cancels a term linear in distance before the logarithm is bounded. -/

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

namespace Thermal
open General.Axial

def slidingCap (R : ℚ) : Budget :=
  (fixed (2+R)).plus (Sheets.offsetCap.times ⟨2,(distanceCap R).slope⟩)

def caloricCap (R : ℚ) : Budget :=
  (slidingCap R).join ((Shears.entries R).energy.plus Heating.incrementCap)

def energyCap (R A E : ℚ) : Budget :=
  (Gas.entries R A E).energy.join (caloricCap R)

def logCap (R : ℚ) : Budget :=
  ⟨max 1 (caloricCap R).value, 2*(caloricCap R).slope⟩

def entropyCap (R A E : ℚ) : Budget := (Gas.entropy R A E).join (logCap R)

variable {R A E : ℚ} {M Y Z b a : ℝ} {p : X}

theorem slide_eq (M Y Z b a : ℝ) (p : X) (c i : Bool) (x : ℝ) :
    ((field M Y Z b a x).field c (.inl (.inr i))).e p =
      (Slide.field (M-(wave x).Q) c i).e p + PositiveSlide.offsetEnergy (M-(wave x).Q) c p := by
  change _ + _ + ((0:ℝ)+0) = _
  rw [add_zero,add_zero]
  rfl

theorem shear_eq (M Y Z b a : ℝ) (p : X) (c : Bool) (i : Hidden.I) (x : ℝ) :
    ((field M Y Z b a x).field c (.inr i)).e p =
      (Hidden.mix b a M i).e p + Carrier.increment Onset.liquid Onset.solid
        (Trigger.path b M (wave x).Q (1/8)) (.inr i) p := by
  change _ + (0:ℝ) + _ = _
  rw [add_zero]
  rfl

theorem gas_eq (M Y Z b a : ℝ) (p : X) (c : Bool) (x : ℝ) :
    ((field M Y Z b a x).field c gas).e p = ((Shock.sample (wave x) M Y Z).field c ()).e p := by
  change _ + (0:ℝ) + (0+0) = _
  rw [add_zero,add_zero,add_zero]
  rfl

theorem sliding (h : Point R A E M Y Z b a p) (c i : Bool) :
    Good R (fun x => ((field M Y Z b a x).field c (.inl (.inr i))).e p) (slidingCap R) := by
  refine ((Sheets.thermal h).sub ((Sheets.offset c).mul h.distance.atan)).congr ?_
  intro x _
  rw [slide_eq]
  simp only [Slide.field,PositiveSlide.offsetEnergy]
  ring

theorem shear (h : Point R A E M Y Z b a p) (c : Bool) (i : Hidden.I) :
    Good R (fun x => ((field M Y Z b a x).field c (.inr i)).e p)
      ((Shears.entries R).energy.plus Heating.incrementCap) := by
  have hs := Shears.material h (Shears.slope h i) (Shears.modulus i.1)
  exact (hs.energy.add (Heating.increment b M p R (.inr i))).congr
    (fun x _ => (shear_eq M Y Z b a p c i x).symm)

theorem caloric (h : Point R A E M Y Z b a p) (c : Bool) (i : Species) (hi : i ≠ gas) :
    Good R (fun x => ((field M Y Z b a x).field c i).e p) (caloricCap R) := by
  rcases i with ((_ | i) | i)
  · exact (hi rfl).elim
  · exact (sliding h c i).joinL _
  · exact (shear h c i).joinR _

theorem lower (M Y Z b a : ℝ) (ht : 0 ≤ p 0) (c : Bool) (i : Species)
    (hi : i ≠ gas) (x : ℝ) :
    1/2 ≤ ((field M Y Z b a x).field c i).e p := by
  rcases i with ((_ | i) | i)
  · exact (hi rfl).elim
  · rw [slide_eq]
    exact (le_add_of_nonneg_right ht).trans
      (PositiveSlide.sliding_lower (M-(wave x).Q) c i p ht).le
  · rw [shear_eq]
    have hh : 1 ≤ (Hidden.mix b a M i).e p :=
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) ht)
    exact (by norm_num : (1:ℝ)/2 ≤ 1).trans
      (hh.trans (le_add_of_nonneg_right (Heating.increment_nonneg b M p (.inr i) x)))

theorem energy (h : Point R A E M Y Z b a p) (c : Bool) (i : Species) :
    Good R (fun x => ((field M Y Z b a x).field c i).e p) (energyCap R A E) := by
  by_cases hi : i = gas
  · subst i
    exact ((Gas.material h c).energy.joinL _).congr
      (fun x _ => (gas_eq M Y Z b a p c x).symm)
  · exact (caloric h c i hi).joinR _

theorem entropy (h : Point R A E M Y Z b a p) (c : Bool) (i : Species) :
    Good R (fun x => (field M Y Z b a x).entropy c i p) (entropyCap R A E) := by
  by_cases hi : i = gas
  · subst i
    exact (Gas.entropy_good h c).joinL _
  · simp only [Regular.caloric M Y Z b a c i hi]
    exact ((caloric h c i hi).logarithm
      (fun x _ => lower M Y Z b a h.forward c i hi x)).joinR _

end Thermal

end Kasumi.Drive.Bound

#print axioms Kasumi.Drive.Bound.Network.card
#print axioms Kasumi.Drive.Bound.Network.first
#print axioms Kasumi.Drive.Bound.Network.second
#print axioms Kasumi.Drive.Bound.Network.power_identity
#print axioms Kasumi.Drive.Bound.Network.load_identity
#print axioms Kasumi.Drive.Bound.Good.count
#print axioms Kasumi.Drive.Bound.Good.difference
#print axioms Kasumi.Drive.Bound.Network.stream_good
#print axioms Kasumi.Drive.Bound.Network.stream_nonneg
#print axioms Kasumi.Drive.Bound.Network.slip
#print axioms Kasumi.Drive.Bound.Network.relative
#print axioms Kasumi.Drive.Bound.Network.absolute
#print axioms Kasumi.Drive.Bound.Network.load_good
#print axioms Kasumi.Drive.Bound.Network.heat
#print axioms Kasumi.Drive.Bound.Network.source_good
#print axioms Kasumi.Drive.Bound.Thermal.slide_eq
#print axioms Kasumi.Drive.Bound.Thermal.shear_eq
#print axioms Kasumi.Drive.Bound.Thermal.gas_eq
#print axioms Kasumi.Drive.Bound.Thermal.sliding
#print axioms Kasumi.Drive.Bound.Thermal.shear
#print axioms Kasumi.Drive.Bound.Thermal.caloric
#print axioms Kasumi.Drive.Bound.Thermal.lower
#print axioms Kasumi.Drive.Bound.Thermal.energy
#print axioms Kasumi.Drive.Bound.Thermal.entropy
