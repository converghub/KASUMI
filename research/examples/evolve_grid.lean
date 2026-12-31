import EvolveNumerical

/-! Tensor interpolation of the amplitude on a space-time cell.
The affine reference is reproduced exactly, so corner defects control the
whole cell. At a shared face the mesh may choose either containing cell. -/
noncomputable section
namespace Kasumi.Evolve.Grid
open Set Coupled General General.Thermal

structure Edge where
  lo : ℝ
  hi : ℝ
  width : lo < hi

def Edge.atEnd (e : Edge) (b : Bool) := if b then e.hi else e.lo

def mix (e : Edge) (s : ℝ) (v : Bool → ℝ) :=
  let q := (s - e.lo) / (e.hi - e.lo)
  (1 - q) * v false + q * v true

variable {e : Edge} {s D : ℝ} {v w : Bool → ℝ}

theorem mix_bound (hs : s ∈ Icc e.lo e.hi) (h : ∀ b, |v b - w b| ≤ D) :
    |mix e s v - mix e s w| ≤ D := by
  let q := (s - e.lo) / (e.hi - e.lo)
  have hp := sub_pos.mpr e.width
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hs.1) hp.le
  have hr : 0 ≤ 1 - q := sub_nonneg.mpr ((div_le_one hp).mpr (sub_le_sub_right hs.2 _))
  calc
    _ = |(1-q) * (v false - w false) + q * (v true - w true)| := by
      unfold mix
      dsimp [q]
      ring_nf
    _ ≤ |(1-q) * (v false - w false)| + |q * (v true - w true)| := abs_add_le _ _
    _ ≤ (1-q)*D + q*D := by
      rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hq]
      exact add_le_add (mul_le_mul_of_nonneg_left (h false) hr)
        (mul_le_mul_of_nonneg_left (h true) hq)
    _ = D := by ring

theorem mix_flat (e : Edge) (s r : ℝ) : mix e s (fun _ => r) = r := by
  unfold mix
  ring

theorem mix_flat_bound (hs : s ∈ Icc e.lo e.hi) {r : ℝ}
    (h : ∀ b, |v b - r| ≤ D) : |mix e s v - r| ≤ D := by
  simpa only [mix_flat] using mix_bound (w := fun _ => r) hs h

theorem mix_time (e : Edge) (s : ℝ) :
    mix e s (fun b => e.atEnd b + 1/2) = s + 1/2 := by
  simp [mix, Edge.atEnd]
  field_simp [sub_ne_zero.mpr e.width.ne']
  ring

theorem mix_end (e : Edge) (b : Bool) (v : Bool → ℝ) : mix e (e.atEnd b) v = v b := by
  cases b <;> simp [mix, Edge.atEnd, div_self (sub_ne_zero.mpr e.width.ne')]

/-- The four Boolean indices select lower or upper ends in order t,x,y,z. -/
structure Cell where
  span : Slot → Edge
  data : Bool → Bool → Bool → Bool → ℝ

def Cell.contains (c : Cell) (x : X) :=
  ∀ j, x j ∈ Icc (c.span j).lo (c.span j).hi

def Cell.certified (c : Cell) (D : ℝ) :=
  ∀ t a b d, |c.data t a b d - ((c.span 0).atEnd t + 1/2)| ≤ D

def Cell.interpolate (c : Cell) (x : X) :=
  mix (c.span 0) (x 0) fun t =>
    mix (c.span 1) (x 1) fun a =>
      mix (c.span 2) (x 2) fun b =>
        mix (c.span 3) (x 3) (c.data t a b)

variable {c : Cell} {x : X} {p : State}

theorem cell_corner (c : Cell) (t a b d : Bool) :
    c.interpolate ![(c.span 0).atEnd t, (c.span 1).atEnd a,
      (c.span 2).atEnd b, (c.span 3).atEnd d] = c.data t a b d := by
  simp [Cell.interpolate, mix_end]

theorem cell_amplitude (hc : c.certified D) (hx : c.contains x) :
    |c.interpolate x - (x 0 + 1/2)| ≤ D := by
  rw [← mix_time (c.span 0) (x 0)]
  exact mix_bound (hx 0) fun t => mix_flat_bound (hx 1) fun a =>
    mix_flat_bound (hx 2) fun b => mix_flat_bound (hx 3) (hc t a b)

theorem cell_energy (hp : Seeded halfSeed p) (hc : c.certified D) (i : Axis)
    (hx : x ∈ box) (hin : c.contains x) :
    |reconstructed c.interpolate i x - (p.field () i).e x| ≤ D * (3 + D) := by
  have hs : Schedule halfSeed := constant_schedule (by norm_num : (0:ℝ) ≤ 1/2)
  have hd : seedDense halfSeed := seed_constant (by norm_num : (0:ℝ) < 1/2)
  have ha := cell_amplitude hc hin
  rw [abs_sub_comm] at ha
  have hb := square_error ha
  rw [abs_of_nonneg (add_nonneg hx.1 (by norm_num : (0:ℝ) ≤ 1/2)),abs_sub_comm] at hb
  rw [seeded_form hp hx,determined_seed hs hd hp hx,forecast,halfSeed,reconstructed,
    add_sub_add_left_eq_sub,← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (beta_bounds hx).1]
  exact (mul_le_of_le_one_left (mul_nonneg (beta_bounds hx).1 (abs_nonneg _))
    (direction_limit i)).trans ((mul_le_of_le_one_left (abs_nonneg _) (beta_bounds hx).2).trans
      (hb.trans (mul_le_mul_of_nonneg_left (by linarith only [hx.2.1])
        ((abs_nonneg _).trans ha))))

variable {ι : Type*} {cells : ι → Cell} {select : X → ι}

def piecewiseAmplitude (cells : ι → Cell) (select : X → ι) : Scalar :=
  fun x => (cells (select x)).interpolate x

theorem grid_energy (hp : Seeded halfSeed p) (hc : ∀ j, (cells j).certified D)
    (cover : ∀ y ∈ box, (cells (select y)).contains y) (i : Axis) (hx : x ∈ box) :
    |reconstructed (piecewiseAmplitude cells select) i x - (p.field () i).e x| ≤ D * (3 + D) :=
  cell_energy hp (hc (select x)) i hx (cover x hx)

def errors (z : Scalar) (p : State) : Set ℝ :=
  {r | ∃ y ∈ box, ∃ i, r = |reconstructed z i y - (p.field () i).e y|}

theorem errors_nonempty (z : Scalar) (p : State) : (errors z p).Nonempty :=
  ⟨_, Thermal.center 1, center_mem zero_le_one le_rfl, 0, rfl⟩

theorem grid_sup (hp : Seeded halfSeed p) (hc : ∀ j, (cells j).certified D)
    (cover : ∀ y ∈ box, (cells (select y)).contains y) :
    sSup (errors (piecewiseAmplitude cells select) p) ≤ D * (3 + D) := by
  apply csSup_le (errors_nonempty _ _)
  rintro _ ⟨y,hy,i,rfl⟩
  exact grid_energy hp hc cover i hy

/-- One cell covering the physical box. The eight initial defects range
from -D to D in equal steps. The final defects are all D. -/
def sample (D : ℝ) : Cell where
  span := Fin.cases ⟨0,1,zero_lt_one⟩ (fun _ => ⟨-1,1,by norm_num⟩)
  data t a b d := if t then 3/2 + D else
    1/2 + ((if a then 4 else -4) + (if b then 2 else -2) + (if d then 1 else -1) : ℝ) * D / 7

theorem sample_contains (D : ℝ) (hx : x ∈ box) : (sample D).contains x := by
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact ⟨hx.1,hx.2.1⟩
  · exact abs_le.mp (hx.2.2 k)

theorem sample_certified (hD : 0 ≤ D) : (sample D).certified D := by
  intro t a b d
  cases t
  · cases a <;> cases b <;> cases d <;> norm_num [sample, Edge.atEnd, abs_le, hD] <;>
      constructor <;> linarith
  · norm_num [sample, Edge.atEnd, abs_le, hD]

theorem sample_attained (hp : Seeded halfSeed p) (hD : 0 ≤ D) :
    |reconstructed (sample D).interpolate 0 (Thermal.center 1) -
      (p.field () 0).e (Thermal.center 1)| = D * (3 + D) := by
  have hs : Schedule halfSeed := constant_schedule (by norm_num : (0:ℝ) ≤ 1/2)
  have hd : seedDense halfSeed := seed_constant (by norm_num : (0:ℝ) < 1/2)
  have hx := center_mem (zero_le_one : (0:ℝ) ≤ 1) le_rfl
  have ht : Thermal.center 1 0 = 1 := by simp [Thermal.center]
  have hz : (sample D).interpolate (Thermal.center 1) = 3/2 + D := by
    rw [Cell.interpolate, ht, show (1:ℝ) = ((sample D).span 0).atEnd true from rfl,
      mix_end]
    simp [sample, mix_flat]
  rw [seeded_form hp hx,determined_seed hs hd hp hx,forecast,reconstructed,hz,ht,beta_center]
  norm_num [direction,halfSeed]
  rw [show (3/2 + D)^2 - 9/4 = D * (3+D) by ring]
  exact abs_of_nonneg (by positivity)

theorem sample_sup (hp : Seeded halfSeed p) (hD : 0 ≤ D) :
    sSup (errors (sample D).interpolate p) = D * (3 + D) := by
  have h : D * (3+D) ∈ upperBounds (errors (sample D).interpolate p) := by
    rintro _ ⟨y,hy,i,rfl⟩
    exact cell_energy hp (sample_certified hD) i hy (sample_contains D hy)
  exact le_antisymm (csSup_le (errors_nonempty _ _) h)
    (le_csSup ⟨_,h⟩ ⟨Thermal.center 1, center_mem zero_le_one le_rfl, 0,
      (sample_attained hp hD).symm⟩)

theorem rational_grid :
    (∃ p, Seeded halfSeed p) ∧ ∀ p, Seeded halfSeed p →
      sSup (errors (sample (1/1024)).interpolate p) = 3073/1048576 := by
  refine ⟨⟨_, started (constant_schedule (by norm_num : (0:ℝ) ≤ 1/2))⟩, ?_⟩
  intro q hq
  rw [sample_sup hq (by norm_num)]
  norm_num

end Kasumi.Evolve.Grid
#print axioms Kasumi.Evolve.Grid.mix_bound
#print axioms Kasumi.Evolve.Grid.mix_flat
#print axioms Kasumi.Evolve.Grid.mix_flat_bound
#print axioms Kasumi.Evolve.Grid.mix_time
#print axioms Kasumi.Evolve.Grid.mix_end
#print axioms Kasumi.Evolve.Grid.cell_corner
#print axioms Kasumi.Evolve.Grid.cell_amplitude
#print axioms Kasumi.Evolve.Grid.cell_energy
#print axioms Kasumi.Evolve.Grid.grid_energy
#print axioms Kasumi.Evolve.Grid.errors_nonempty
#print axioms Kasumi.Evolve.Grid.grid_sup
#print axioms Kasumi.Evolve.Grid.sample_contains
#print axioms Kasumi.Evolve.Grid.sample_certified
#print axioms Kasumi.Evolve.Grid.sample_attained
#print axioms Kasumi.Evolve.Grid.sample_sup
#print axioms Kasumi.Evolve.Grid.rational_grid
