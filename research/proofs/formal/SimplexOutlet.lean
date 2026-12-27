import SimplexAffineBound
import SimplexSortedClip

/-! Dyadic reconstruction and enclosure for one outlet face, before
any geometric subdivision. The input change is the one actually applied
in the RT term. An arbitrary interior potential is allowed. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {C : Type} {d n : ℕ} {Q : Samples C d} {i : C}

def speedPairs (U : SpeedData Q i) := integerControl (writeV U.v U.exponent) (writeE U.e U.exponent)
def traceDen (d k l : ℕ) := 2*Nat.factorial (d+1)*((2:ℕ)^k)^(d-1)*(2:ℕ)^l
def shiftTrace (d k l : ℕ) (r : DyadicCoord) : ℤ :=
  2 * (Nat.factorial (d+1) : ℤ) * ((2:ℤ)^k)^(d-1) * Nat.factorial (d-1) * align r l

def outlet2 {Q : Samples C 2} {i : C} (U : SpeedData Q i) (e : Labels Plane) (r : DyadicCoord) :=
  faceNet2 e (speedPairs U) (cornerData Q i) (shiftTrace 2 (Q.exponent i) U.exponent r)

def outlet3 {Q : Samples C 3} {i : C} (U : SpeedData Q i) (e : Labels Space) (r : DyadicCoord) :=
  faceNet3 e (speedPairs U) (cornerData Q i) (shiftTrace 3 (Q.exponent i) U.exponent r)

def faceProfile (G : Grid C (Fin d)) (i : C) (e : Labels (Fin d))
    (f : Side (Fin d)) (δ : Side (Fin d) → ℝ) (c : Index (Fin d) n → ℝ) (x : Pt (Fin d)) :=
  normal (updated (applyMatrix (G.metric i) (G.velocity i)) δ c) (e f) (remap e x)

theorem data_pairs (U : SpeedData Q i) (hz : ∀ j f, Q.midSpeed i j f f = 0) :
    DoubleData (predictor Q i) (speedPairs U) ((2:ℝ)^U.exponent) := by
  rw [predictor,← U.exactV,← U.exactE]
  rw [← U.exactE] at hz
  exact control_scale (fun j f => common_exponent (U.v j f) (U.boundedV j f))
    (fun j f g => common_exponent (U.e j f g) (U.boundedE j f g)) hz

theorem traceDen_pos (d k l : ℕ) : 0 < (traceDen d k l : ℝ) := by
  have h := Nat.factorial_pos (d+1)
  unfold traceDen
  positivity

theorem traceDen_cast (d k l : ℕ) :
    (traceDen d k l : ℝ) = 2*fact (d+1)*((2:ℝ)^k)^(d-1)*(2:ℝ)^l := by
  simp [traceDen,fact]

theorem shift_cast (d k l : ℕ) {r : DyadicCoord} (hr : r.shift ≤ l) :
    (shiftTrace d k l r : ℝ) = (traceDen d k l : ℝ) * (fact (d-1)*decode r) := by
  rw [traceDen_cast,shiftTrace]
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,common_exponent _ hr,fact]
  ring

theorem rows2 (f : Side Plane) : (faceRows f 3).card = 4 := by
  have h := row_factor planeRule4 (by decide) f
  norm_num [fact,Nat.factorial] at h
  exact_mod_cast (show ((faceRows f 3).card : ℝ) = 4 by linarith)

theorem rows3 (f : Side Space) : (faceRows f 4).card = 15 := by
  have h := row_factor spaceRule5 (by decide) f
  norm_num [fact,Nat.factorial] at h
  exact_mod_cast (show ((faceRows f 4).card : ℝ) = 15 by linarith)

theorem outlet_profile2 {Q : Samples C 2} (hq : Checked Q mixed2) (i : C) (U : SpeedData Q i)
    (hz : ∀ j f, Q.midSpeed i j f f = 0) (e : Labels Plane) (δ : Side Plane → ℝ)
    (c : Index Plane n → ℝ) {r : DyadicCoord} (hr : r.shift ≤ U.exponent)
    (hδ : decode r = δ (e (some 1))) (x : Pt Plane) (hx : OnFace (some 1) x) :
    traceBlend (outlet2 U e r) x = (traceDen 2 (Q.exponent i) U.exponent : ℝ) *
      faceProfile (makeGrid Q adj2 det2) i e (some 1) δ c x := by
  have hF := domain_quadratic Q i
  have hJ := exact_corners hq i
  have hs : 0 < (2:ℝ)^Q.exponent i := by positivity
  have hp := (orientation2 hF hs hJ (hq.orientation i) (inside_knot (e none))).1
  have ht := shift_cast 2 (Q.exponent i) _ hr
  rw [hδ,traceDen_cast] at ht
  rw [traceDen_cast]
  simp only [show (2:ℕ)-1 = 1 from rfl,pow_one] at ht ⊢
  exact normal_net2 hF hs hJ (nodal_shape _ _) (data_pairs U hz) e
    (signed_cast (hq.orientation i)) hp δ c ht hx

theorem outlet_profile3 {Q : Samples C 3} (hq : Checked Q mixed3) (i : C) (U : SpeedData Q i)
    (hz : ∀ j f, Q.midSpeed i j f f = 0) (e : Labels Space) (δ : Side Space → ℝ)
    (c : Index Space n → ℝ) {r : DyadicCoord} (hr : r.shift ≤ U.exponent)
    (hδ : decode r = δ (e (some 2))) (x : Pt Space) (hx : OnFace (some 2) x) :
    traceBlend (outlet3 U e r) x = (traceDen 3 (Q.exponent i) U.exponent : ℝ) *
      faceProfile (makeGrid Q adj3 det3) i e (some 2) δ c x := by
  have hF := domain_quadratic Q i
  have hJ := exact_corners hq i
  have hs : 0 < (2:ℝ)^Q.exponent i := by positivity
  have hp := (orientation3 hF hs hJ (hq.orientation i) (inside_knot (e none))).1
  have ht := shift_cast 3 (Q.exponent i) _ hr
  rw [hδ,traceDen_cast] at ht
  rw [traceDen_cast]
  exact normal_net3 hF hs hJ (nodal_shape _ _) (data_pairs U hz) e
    (signed_cast (hq.orientation i)) hp δ c ht hx

theorem envelope_extrema {p : ℕ} (f : Side (Fin d)) (h : Row d p → ℤ)
    (hf : (faceRows f p).Nonempty) :
    ∃ v ∈ faceRows f p, ∃ w ∈ faceRows f p,
      Envelopes f h (affineDefect h v) (affineDefect h w) := by
  obtain ⟨v,hv,hm⟩ := (faceRows f p).exists_min_image (affineDefect h) hf
  obtain ⟨w,hw,hM⟩ := (faceRows f p).exists_max_image (affineDefect h) hf
  exact ⟨v,hv,w,hw,fun u hu => ⟨hm u hu,hM u hu⟩⟩

theorem outlet_bounds2 {Q : Samples C 2} (hq : Checked Q mixed2) (i : C) (U : SpeedData Q i)
    (hz : ∀ j f, Q.midSpeed i j f f = 0) (e : Labels Plane) (δ : Side Plane → ℝ)
    (c : Index Plane n → ℝ) {r : DyadicCoord} (hr : r.shift ≤ U.exponent)
    (hδ : decode r = δ (e (some 1))) {a b : ℤ}
    (hb : Envelopes (some 1) (outlet2 U e r) a b) :
    let q := faceProfile (makeGrid Q adj2 det2) i e (some 1) δ c
    let m := 4*(traceDen 2 (Q.exponent i) U.exponent : ℝ) * edgeIntegral (negativePart q)
    lowerMean (some 1) edgeMean (outlet2 U e r) a ≤ m ∧
      m ≤ upperMean (some 1) edgeMean (outlet2 U e r) b := by
  have hh : RowSymmetric (outlet2 U e r) := net_symmetric _ _ _
  have hi := intersect_bounds measure2 (by decide) edge_mean hh hb (traceDen_pos _ _ _) _
    (outlet_profile2 hq i U hz e δ c hr hδ)
  rw [show (faceRows (some (1:Plane)) (2+1)).card = 4 from rows2 _] at hi
  norm_num only [show fact (2-1) = 1 by norm_num [fact],
    Nat.cast_ofNat,mul_one] at hi
  exact hi

theorem outlet_bounds3 {Q : Samples C 3} (hq : Checked Q mixed3) (i : C) (U : SpeedData Q i)
    (hz : ∀ j f, Q.midSpeed i j f f = 0) (e : Labels Space) (δ : Side Space → ℝ)
    (c : Index Space n → ℝ) {r : DyadicCoord} (hr : r.shift ≤ U.exponent)
    (hδ : decode r = δ (e (some 2))) {a b : ℤ}
    (hb : Envelopes (some 2) (outlet3 U e r) a b) :
    let q := faceProfile (makeGrid Q adj3 det3) i e (some 2) δ c
    let m := 30*(traceDen 3 (Q.exponent i) U.exponent : ℝ) * triangleIntegral (negativePart q)
    lowerMean (some 2) areaMean (outlet3 U e r) a ≤ m ∧
      m ≤ upperMean (some 2) areaMean (outlet3 U e r) b := by
  have hh : RowSymmetric (outlet3 U e r) := net_symmetric _ _ _
  have hi := intersect_bounds measure3 (by decide) area_mean hh hb (traceDen_pos _ _ _) _
    (outlet_profile3 hq i U hz e δ c hr hδ)
  rw [show (faceRows (some (2:Space)) (3+1)).card = 15 from rows3 _] at hi
  norm_num [
    show fact (3-1) = 2 by norm_num [fact,Nat.factorial],Nat.cast_ofNat] at hi
  exact hi

end Kasumi.Simplex

#print axioms Kasumi.Simplex.data_pairs
#print axioms Kasumi.Simplex.traceDen_pos
#print axioms Kasumi.Simplex.traceDen_cast
#print axioms Kasumi.Simplex.shift_cast
#print axioms Kasumi.Simplex.rows2
#print axioms Kasumi.Simplex.rows3
#print axioms Kasumi.Simplex.outlet_profile2
#print axioms Kasumi.Simplex.outlet_profile3
#print axioms Kasumi.Simplex.envelope_extrema
#print axioms Kasumi.Simplex.outlet_bounds2
#print axioms Kasumi.Simplex.outlet_bounds3
