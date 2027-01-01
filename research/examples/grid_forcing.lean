import grid_coupled
import grid_integer
import grid_units

/-! One beam drives the incident heat and the pressure load. The load is
scattered only at entries of the illuminated rows. Repeated rows and
signed or repeated face indices add their contributions. -/
namespace Kasumi.Grid.Integer.Sparse.Model

open Incident

variable (m : Model) {u : Units} {K : ℕ} (b : Beam m.Line (Fin K) u) (n : ℕ)

@[inline] def scatterRay (z : Array ℤ) (j : Fin K) :=
  scatter (u.n * Quadrature.pressure (b.ray j) n) z m.rows[b.row j].entries

def beamForce : Array ℤ :=
  (Array.ofFn (id : Fin K → Fin K)).foldl (m.scatterRay b n) (Array.replicate m.m2.size 0)

theorem scatterRays_size (z : Array ℤ) (js : List (Fin K)) :
    (js.foldl (m.scatterRay b n) z).size = z.size := by
  induction js generalizing z with
  | nil => rfl
  | cons j js ih => rw [List.foldl_cons,ih,scatterRay,scatter_size]

theorem scatterRays_eq (z : Array ℤ) (js : List (Fin K)) (i : ℕ) (hi : i < z.size) :
    get (js.foldl (m.scatterRay b n) z) i = get z i +
      (js.map fun j => coefficient i m.rows[b.row j].entries *
        (u.n * Quadrature.pressure (b.ray j) n)).sum := by
  induction js generalizing z with
  | nil => simp
  | cons j js ih =>
    have hj : i < (m.scatterRay b n z j).size := by rwa [scatterRay,scatter_size]
    rw [List.foldl_cons,ih _ hj,scatterRay,scatter_eq _ _ _ i hi,List.map_cons,List.sum_cons,
      add_assoc]

theorem beamForce_size : (m.beamForce b n).size = m.m2.size := by
  rw [beamForce,← Array.foldl_toList,scatterRays_size,Array.size_replicate]

theorem beamForce_entry (i : m.Col) :
    get (m.beamForce b n) i =
      u.n * ∑ j, coefficient i m.rows[b.row j].entries * Quadrature.pressure (b.ray j) n := by
  have hi : i.val < (Array.replicate m.m2.size (0:ℤ)).size := by
    rw [Array.size_replicate]
    exact i.isLt
  rw [beamForce,← Array.foldl_toList,Array.toList_ofFn,scatterRays_eq _ _ _ _ _ _ hi,
    get_lt _ _ hi,Array.getElem_replicate,zero_add,List.map_ofFn,List.sum_ofFn,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem beamForce_eq (hc : m.check = true) (hs : m.S = u.V) (hl : m.L = u.n^3) :
    (m.dense hc).endpoint (vector m.m2.size (m.beamForce b n)) =
      b.force (m.dense hc).mesh n := by
  funext i
  change (get (m.beamForce b n) i : ℝ) / ((m.S*m.L : ℤ) : ℝ) = _
  rw [Beam.force,m.beamForce_entry b n i,hs,hl]
  push_cast
  rfl

/-- Accumulate over cells and their four subrays without constructing
the full product index set. At the centre rule all four subrays coincide. -/
def beamTotal (f : Column u → ℤ) : ℤ :=
  total fun j : Fin K => total fun k : Fin 4 => f (b.ray j k)

theorem beamTotal_eq (f : Column u → ℤ) :
    m.beamTotal b f = ∑ i, f (b.lines i) := by
  simp only [beamTotal,total_eq,Fintype.sum_prod_type,Beam.lines]

def beamSweep : ℚ :=
  (m.beamTotal b (fun c => c.exposed n * c.dose) : ℚ) / u.denominator

def beamRounding : ℚ :=
  (m.beamTotal b (fun c => c.exposed n) : ℚ) / u.denominator

def beamStep : ℤ := m.beamTotal b fun c => c.sample n

def beamSample : ℚ :=
  (total (fun i : Fin n => m.beamStep b i) : ℚ) / u.sampleDen

theorem beamSweep_eq : (m.beamSweep b n : ℝ) = b.sweep n := by
  rw [beamSweep,beamTotal_eq,Beam.sweep,Series.lowerNum]
  push_cast
  rfl

theorem beamRounding_eq : (m.beamRounding b n : ℝ) = b.rounding n := by
  rw [beamRounding,beamTotal_eq,Beam.rounding,Series.slackNum]
  push_cast
  rfl

theorem beamStep_eq : m.beamStep b n = ∑ j, ∑ k, (b.ray j k).sample n := by
  simp only [beamStep,beamTotal,total_eq]

theorem beamSample_num :
    m.beamSample b n = ((∑ i ∈ Finset.range n, m.beamStep b i : ℤ) : ℚ) / u.sampleDen := by
  rw [beamSample,total_eq,Fin.sum_univ_eq_sum_range (fun j => m.beamStep b j)]

theorem beamSample_succ :
    m.beamSample b (n+1) = m.beamSample b n + (m.beamStep b n : ℚ) / u.sampleDen := by
  rw [beamSample_num,Finset.sum_range_succ,Int.cast_add,add_div,beamSample_num]

theorem beamSample_eq : (m.beamSample b n : ℝ) = b.sampled n := by
  rw [beamSample_num,Beam.sampled,Series.midpointNum]
  simp only [beamStep,beamTotal_eq]
  push_cast
  rfl

end Kasumi.Grid.Integer.Sparse.Model

#print axioms Kasumi.Grid.Integer.Sparse.Model.scatterRays_size
#print axioms Kasumi.Grid.Integer.Sparse.Model.scatterRays_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.beamForce_size
#print axioms Kasumi.Grid.Integer.Sparse.Model.beamForce_entry
#print axioms Kasumi.Grid.Integer.Sparse.Model.beamForce_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.beamTotal_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.beamSweep_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.beamRounding_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.beamStep_eq
#print axioms Kasumi.Grid.Integer.Sparse.Model.beamSample_num
#print axioms Kasumi.Grid.Integer.Sparse.Model.beamSample_succ
#print axioms Kasumi.Grid.Integer.Sparse.Model.beamSample_eq
