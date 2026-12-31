import wave_bound_gas

/-! The two sliding fluids. The pair transfer cancels the moving frame and the
common sheet displacement, so its strength slope vanishes exactly. -/

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

namespace Sheets

variable {R A E : ℚ} {M Y Z b a : ℝ} {p : X}

def offsetCap := fixed (1/2)

def speedCap (R : ℚ) :=
  ((distanceCap R).plus offsetCap).plus (fixed 1)

def inputCap (R : ℚ) := (fixed 2).times ((distanceCap R).plus offsetCap)

def entries (R : ℚ) : Nine where
  density := fixed 1
  velocity := (frameCap R).join (speedCap R)
  energy := (fixed (2+R)).plus (offsetCap.times (distanceCap R))
  pressure := fixed 1
  flux := offsetCap
  deformation := fixed 0
  stored := fixed 0
  viscosity := fixed 1
  stress := fixed 1

theorem offset (c : Bool) : Good R (fun _ => Slide.offset c) offsetCap := by
  apply Good.number
  cases c <;> norm_num [Slide.offset,Slide.sign,abs_div]

theorem drift (ht : 0 ≤ p 0) (i : Bool) : |Slide.sign i * Slide.drift p| ≤ 1 := by
  have hd : Slide.drift p ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp : 0 ≤ Slide.drift p := (Real.exp_pos _).le
  rw [abs_mul,abs_of_nonneg hp]
  cases i <;> simpa [Slide.sign] using hd

theorem motion (ht : 0 ≤ p 0) (i : Bool) :
    Good R (fun _ => Slide.sign i * Slide.drift p) (fixed 1) :=
  Good.number (by simpa using drift ht i)

theorem thermal (h : Point R A E M Y Z b a p) :
    Good R (fun _ => 2 + p 0 - (Slide.drift p)^2/2) (fixed (2+R)) := by
  have hd : Slide.drift p ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [h.forward])
  have hp : 0 ≤ Slide.drift p := (Real.exp_pos _).le
  have ht := (le_abs_self _).trans (h.coord 0)
  have hr := h.wide
  apply Good.number
  norm_num
  exact abs_le.mpr ⟨by nlinarith [h.forward],by nlinarith [sq_nonneg (Slide.drift p)]⟩

theorem viscosity (j l : Axis) :
    Good R (fun _ => Slide.shear j l + Slide.shear l j) (fixed 1) := by
  apply Good.number
  fin_cases j <;> fin_cases l <;> norm_num [Slide.shear]

theorem stress (j l : Axis) :
    Good R (fun _ => (if j = l then -1 else 0) + (Slide.shear j l + Slide.shear l j))
      (fixed 1) := by
  apply Good.number
  fin_cases j <;> fin_cases l <;> norm_num [Slide.shear]

theorem material (h : Point R A E M Y Z b a p) (c i : Bool) :
    Material R p (fun x => Slide.field (M - (wave x).Q) c i) (entries R) := by
  refine ⟨unitCap,?_,(thermal h).sub ((offset c).mul h.distance),unitCap,
    fun j => (offset c).whenTrue (j = 0), fun _ _ => zeroCap,zeroCap,viscosity,?_⟩
  · intro j
    have hs := (h.distance.add (offset c)).add (motion h.forward i)
    exact Good.branch (j = 0) (h.frame.joinL _) ((hs.whenTrue (j = 1)).joinR _)
  · exact fun j l => (stress j l).congr (fun _ _ => (Slide.stress _ _ _ p j l).symm)

theorem input (h : Point R A E M Y Z b a p) (c i : Bool) :
    Good R (fun x => Slide.supply (M - (wave x).Q) c i p) (inputCap R) := by
  have hd : Good R (fun _ => -2 * Slide.sign i * Slide.drift p) (fixed 2) := by
    apply Good.number
    rw [mul_assoc,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    simpa using mul_le_mul_of_nonneg_left (drift h.forward i) (by norm_num : (0:ℝ) ≤ 2)
  exact hd.mul (h.distance.add (offset c))

theorem transfer (h : Point R A E M Y Z b a p) (c i j : Bool) (r : Axis) :
    Good R (fun x => (Slide.field (M - (wave x).Q) c j).v p r -
      (Slide.field (M - (wave x).Q) c i).v p r) (fixed 2) := by
  have hd : Good R (fun _ => Slide.sign j * Slide.drift p - Slide.sign i * Slide.drift p)
      (fixed 2) := by
    apply Good.number
    exact (abs_sub _ _).trans ((add_le_add (drift h.forward j) (drift h.forward i)).trans_eq
      (by norm_num))
  refine (hd.whenTrue (r = 1)).congr ?_
  intro x _
  fin_cases r <;> simp [Slide.field,Slide.speed]

end Sheets

end Kasumi.Drive.Bound

/-! Eight shearing carriers. Their base fields are constant as functions of strength.
The stored energy uses the exact contraction of a simple shear. -/

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

namespace Shears

variable {R A E : ℚ} {M Y Z b a G k : ℝ} {p : X}

def elasticCap (R : ℚ) := (((fixed 2).times (fixed (R^2))).times (fixed (R^2))).repeatSum 3

def entries (R : ℚ) : Nine where
  density := fixed 1
  velocity := (fixed R).plus ((fixed R).times (fixed R))
  energy := (fixed 1).plus ((fixed R).square.times (fixed R))
  pressure := fixed 1
  flux := fixed 0
  deformation := fixed (R^2)
  stored := fixed (3+R^4)
  viscosity := fixed R
  stress := ((fixed 1).plus (fixed R)).plus (elasticCap R)

theorem modulus (i : Fin 4) : |Hidden.modulus i| ≤ 2 := by
  unfold Hidden.modulus
  split
  · norm_num
  · split <;> norm_num

theorem slope (h : Point R A E M Y Z b a p) (i : Hidden.I) :
    |Hidden.slope b a i| ≤ (R : ℝ) := by
  simp only [Hidden.slope]
  split <;> split <;> first | exact h.left | exact h.right |
    simpa only [abs_neg] using h.left | simpa only [abs_neg] using h.right

theorem parameter (h : Point R A E M Y Z b a p) (hk : |k| ≤ (R : ℝ)) :
    |k * p 0| ≤ (R : ℝ)^2 := by
  rw [abs_mul,pow_two]
  exact mul_le_mul hk (h.coord 0) (abs_nonneg _) (zero_le_one.trans h.wide)

theorem deformation (h : Point R A E M Y Z b a p) (hk : |k| ≤ (R : ℝ)) (i j : Axis) :
    Good R (fun _ => shearMap (k * p 0) i j) (fixed (R^2)) := by
  have hs := parameter h hk
  have h₁ : 1 ≤ |(R : ℝ)| := h.wide.trans (le_abs_self _)
  apply Good.number
  rw [Rat.cast_pow]
  fin_cases i <;> fin_cases j <;>
    simp +decide [shearMap,eye,shearGrad] <;> first | exact hs | exact h₁ | positivity

theorem contraction (u : ℝ) : contract (shearMap u) (shearMap u) = 3+u^2 := by
  simp +decide [contract,shearMap,eye,shearGrad,Fin.sum_univ_three]
  ring

theorem stored (h : Point R A E M Y Z b a p) (hk : |k| ≤ (R : ℝ)) (hg : |G| ≤ 2) :
    Good R (fun _ => G/2 * contract (shearMap (k*p 0)) (shearMap (k*p 0)))
      (fixed (3+R^4)) := by
  have h₁ : |G/2| ≤ 1 := by rw [abs_div]; norm_num; linarith
  have h₂ : |3+(k*p 0)^2| ≤ (3+(R : ℝ)^4) := by
    rw [abs_of_nonneg (by positivity)]
    have hb := pow_le_pow_left₀ (abs_nonneg _) (parameter h hk) 2
    rw [sq_abs,← pow_mul] at hb
    exact add_le_add_left hb _
  apply Good.number
  rw [contraction,abs_mul]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) zero_le_one).trans_eq (by simp)

theorem viscosity (hk : |k| ≤ (R : ℝ)) (i j : Axis) :
    Good R (fun _ => k * (shearGrad i j + shearGrad j i)) (fixed R) := by
  apply Good.number
  have hr := Rat.cast_nonneg.mp ((abs_nonneg _).trans hk)
  fin_cases i <;> fin_cases j <;> norm_num [shearGrad] <;> assumption

theorem stress (h : Point R A E M Y Z b a p) (hk : |k| ≤ (R : ℝ)) (hg : |G| ≤ 2)
    (i j : Axis) :
    Good R (fun _ => (General.Shear.field G k M).stress p i j) (entries R).stress := by
  have hG : Good R (fun _ => G) (fixed 2) := Good.number (by simpa using hg)
  have he := Good.sum fun l : Axis =>
    (hG.mul (deformation h hk i l)).mul (deformation h hk j l)
  simp only [Axis,Fintype.card_fin] at he
  refine (((unitCap.neg.whenTrue (i = j)).add (viscosity hk i j)).add he).congr ?_
  intro _ _
  exact (General.Shear.stress G k M p i j).symm

theorem material (h : Point R A E M Y Z b a p) (hk : |k| ≤ (R : ℝ)) (hg : |G| ≤ 2) :
    Material R p (fun _ => General.Shear.field G k M) (entries R) := by
  have hd : Good R (fun _ => k) (fixed R) := Good.number hk
  refine ⟨unitCap,?_,unitCap.add (hd.sq.mul (Good.number (h.coord 0))),unitCap,
    fun _ => zeroCap,deformation h hk,stored h hk hg,viscosity hk,stress h hk hg⟩
  exact fun j => ((Good.number h.m).add (hd.mul (Good.number (h.coord 2)))).whenTrue (j = 0)

end Shears

end Kasumi.Drive.Bound

/-! The active transfer law. The gate estimate is global and therefore independent
of the translation b, M and of the size of the observation window. -/

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

namespace Heating

variable {R : ℚ}

def activation : Budget := ⟨1/4,1⟩

def incrementCap : Budget := ⟨1,3/4⟩

def supplyCap : Budget := ⟨3/16,5/4⟩

theorem gate_diff (x y : ℝ) : |Trigger.gate x - Trigger.gate y| ≤ 4*|x-y| := by
  let f := fun z : ℝ => (1-z^2)/(1+z^2)
  have hf (t : ℝ) : |f t| ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mp (Trigger.gate_bounds t).2
  have hp : 0 < (1+x^2)*(1+y^2) := by positivity
  have hm : |x+y| ≤ (1+x^2)*(1+y^2) := by
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg (x+1/2),sq_nonneg (y+1/2),
      sq_nonneg (x-1/2),sq_nonneg (y-1/2),sq_nonneg (x*y)]
  have h₁ : |f x + f y| ≤ 2 :=
    (abs_add_le _ _).trans ((add_le_add (hf x) (hf y)).trans_eq (by norm_num))
  have h₂ : |f x - f y| ≤ 2*|x-y| := by
    have he : f x - f y = 2*((x+y)/((1+x^2)*(1+y^2)))*(y-x) := by
      dsimp [f]
      field_simp
      ring
    rw [he,abs_mul,abs_mul,abs_div,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_sub_comm y]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num) ((div_le_iff₀ hp).mpr (by simpa))) (abs_nonneg _)
  change |f x ^ 2 - f y ^ 2| ≤ _
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem gate_shift (R : ℚ) (z : ℝ) :
    Good R (fun x => Trigger.gate (z+(wave x).Q)) ⟨1,4⟩ := by
  refine ⟨by norm_num,by norm_num,?_,?_⟩
  · intro x _
    obtain ⟨hl,hu⟩ := Trigger.gate_bounds (z+(wave x).Q)
    rw [Real.norm_of_nonneg hl]
    simpa using hu
  · intro x hx y hy
    have hb := gate_diff (z+(wave x).Q) (z+(wave y).Q)
    simpa [wave_Q hx.1,wave_Q hy.1,Real.norm_eq_abs] using hb

variable (b M : ℝ) (p : X)

theorem beta (R : ℚ) :
    Good R (fun x => Trigger.beta b M (wave x).Q p) activation := by
  have hc (y : ℝ) : Good R (fun _ => Trigger.gate y) (fixed 1) := by
    apply Good.number
    rw [abs_of_nonneg (Trigger.gate_bounds y).1]
    simpa using (Trigger.gate_bounds y).2
  have hh : Good R (fun _ => (1/4:ℝ)) (fixed (1/4)) :=
    Good.number (by norm_num [abs_div])
  have h₁ := gate_shift R (p 1 - (M+b*p 2)*p 0)
  simp only [Trigger.beta,Fin.prod_univ_three]
  exact (hh.mul ((h₁.mul (hc (p 2))).mul (hc (p 3)))).weaken
    (by norm_num [activation,fixed,times]) (by norm_num [activation,fixed,times])

theorem amp (R : ℚ) :
    Good R (fun x => Trigger.amp b M (wave x).Q p) activation := by
  have ht : Good R (fun _ => (p 0)^2 / (1+(p 0)^2)) (fixed 1) := by
    apply Good.number
    rw [abs_of_nonneg (by positivity),Rat.cast_one,div_le_iff₀ (by positivity)]
    linarith
  refine (((beta b M p R).mul ht).weaken (v := activation)
    (by norm_num [activation,fixed,times]) (by norm_num [activation,fixed,times])).congr ?_
  intro x _
  rw [Trigger.amp,mul_div_assoc]

theorem speed (R : ℚ) :
    Good R (fun x => Trigger.speed b M (wave x).Q p) activation := by
  have ht : Good R (fun _ => (2*p 0) / (1+(p 0)^2)^2) (fixed 1) := by
    apply Good.number
    rw [abs_div,abs_of_pos (by positivity : 0 < (1+(p 0)^2)^2),Rat.cast_one,
      div_le_iff₀ (by positivity),one_mul,abs_le]
    constructor <;> nlinarith only [sq_nonneg (p 0-1),sq_nonneg (p 0+1),
      sq_nonneg (p 0),sq_nonneg ((p 0)^2)]
  refine (((beta b M p R).mul ht).weaken (v := activation)
    (by norm_num [activation,fixed,times]) (by norm_num [activation,fixed,times])).congr ?_
  intro x _
  rw [Trigger.speed,← mul_div_assoc]

theorem path (R : ℚ) :
    Good R (fun x => Trigger.path b M (wave x).Q (1/8) p) ⟨1/8,3/4⟩ := by
  have hc : Good R (fun _ => 2*(1/8:ℝ)) (fixed (1/4)) :=
    Good.number (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hh := amp b M p R
  exact (hh.sq.add (hc.mul hh)).weaken
    (by norm_num [activation,fixed,plus,times,square])
    (by norm_num [activation,fixed,plus,times,square])

theorem power (R : ℚ) :
    Good R (fun x => Trigger.power b M (wave x).Q (1/8) p) supplyCap := by
  have hd : Good R (fun _ => (1/8:ℝ)) (fixed (1/8)) := Good.number (by norm_num [abs_div])
  have hc : Good R (fun _ => (2:ℝ)) (fixed 2) := Good.number (by norm_num)
  exact ((hc.mul (speed b M p R)).mul (hd.add (amp b M p R))).weaken
    (by norm_num [activation,supplyCap,fixed,plus,times])
    (by norm_num [activation,supplyCap,fixed,plus,times])

end Heating

end Kasumi.Drive.Bound

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

namespace Heating
open General.Axial

variable (b M : ℝ) (p : X) (R : ℚ)

theorem path_positive (x : ℝ) :
    0 ≤ Trigger.path b M (wave x).Q (1/8) p ∧ Trigger.path b M (wave x).Q (1/8) p ≤ 1 := by
  obtain ⟨hh,hk⟩ := Trigger.path_bounds (δ := 1/8) b M (wave x).Q (by norm_num) (by norm_num) p
  exact ⟨hh,hk.trans (by norm_num)⟩

theorem complement :
    Good R (fun x => 1 - Trigger.path b M (wave x).Q (1/8) p) incrementCap := by
  have hh := path b M p R
  refine ⟨by norm_num [incrementCap],hh.gain,?_,?_⟩
  · intro x _
    obtain ⟨hl,hk⟩ := path_positive b M p x
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hk)]
    exact (sub_le_self _ hl).trans_eq (by simp [incrementCap])
  · intro x hx y hy
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact hh.rate _ hx _ hy

theorem increment (i : Species) :
    Good R (fun x => Carrier.increment Onset.liquid Onset.solid
      (Trigger.path b M (wave x).Q (1/8)) i p) incrementCap := by
  have hw := complement b M p R
  by_cases hi : i = Onset.liquid
  · have hn : i ≠ Onset.solid := hi ▸ (by decide : Onset.liquid ≠ Onset.solid)
    simp only [Carrier.increment,if_pos hi,if_neg hn,add_zero]
    exact (path b M p R).weaken (by norm_num [incrementCap]) (by norm_num [incrementCap])
  · simp only [Carrier.increment,if_neg hi,zero_add]
    exact hw.whenTrue (i = Onset.solid)

theorem increment_nonneg (i : Species) (x : ℝ) :
    0 ≤ Carrier.increment Onset.liquid Onset.solid (Trigger.path b M (wave x).Q (1/8)) i p := by
  obtain ⟨hl,hk⟩ := path_positive b M p x
  unfold Carrier.increment
  exact add_nonneg (by split <;> first | exact hl | exact le_rfl)
    (by split <;> first | exact sub_nonneg.mpr hk | exact le_rfl)

theorem supply (i : Species) :
    Good R (fun x => Carrier.supply Onset.liquid Onset.solid
      (Ignition.source b M (wave x).Q (1/8) (Trigger.path b M (wave x).Q (1/8))) i p)
      supplyCap := by
  have hw := power b M p R
  simp only [Ignition.active_source (δ := 1/8) b M _ (by norm_num) (by norm_num)]
  by_cases hi : i = Onset.liquid
  · have hn : i ≠ Onset.solid := hi ▸ (by decide : Onset.liquid ≠ Onset.solid)
    simp only [Carrier.supply,if_pos hi,if_neg hn,sub_zero]
    exact hw
  · simp only [Carrier.supply,if_neg hi,zero_sub]
    exact (hw.whenTrue (i = Onset.solid)).neg

end Heating

end Kasumi.Drive.Bound

#print axioms Kasumi.Drive.Bound.Sheets.offset
#print axioms Kasumi.Drive.Bound.Sheets.drift
#print axioms Kasumi.Drive.Bound.Sheets.motion
#print axioms Kasumi.Drive.Bound.Sheets.thermal
#print axioms Kasumi.Drive.Bound.Sheets.viscosity
#print axioms Kasumi.Drive.Bound.Sheets.stress
#print axioms Kasumi.Drive.Bound.Sheets.material
#print axioms Kasumi.Drive.Bound.Sheets.input
#print axioms Kasumi.Drive.Bound.Sheets.transfer
#print axioms Kasumi.Drive.Bound.Shears.modulus
#print axioms Kasumi.Drive.Bound.Shears.slope
#print axioms Kasumi.Drive.Bound.Shears.parameter
#print axioms Kasumi.Drive.Bound.Shears.deformation
#print axioms Kasumi.Drive.Bound.Shears.contraction
#print axioms Kasumi.Drive.Bound.Shears.stored
#print axioms Kasumi.Drive.Bound.Shears.viscosity
#print axioms Kasumi.Drive.Bound.Shears.stress
#print axioms Kasumi.Drive.Bound.Shears.material
#print axioms Kasumi.Drive.Bound.Heating.gate_diff
#print axioms Kasumi.Drive.Bound.Heating.gate_shift
#print axioms Kasumi.Drive.Bound.Heating.beta
#print axioms Kasumi.Drive.Bound.Heating.amp
#print axioms Kasumi.Drive.Bound.Heating.speed
#print axioms Kasumi.Drive.Bound.Heating.path
#print axioms Kasumi.Drive.Bound.Heating.power
#print axioms Kasumi.Drive.Bound.Heating.path_positive
#print axioms Kasumi.Drive.Bound.Heating.complement
#print axioms Kasumi.Drive.Bound.Heating.increment
#print axioms Kasumi.Drive.Bound.Heating.increment_nonneg
#print axioms Kasumi.Drive.Bound.Heating.supply
