import CoulombR12.Returns.Fibres

/-! A geometric mean bound for two distinct launch maps. First average
in a common terminal ball. Its intersection volume controls the close
pairs from below, and only pairs at separation < 4p can contribute. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Returns
namespace Overlap

structure Flight where
  domain : Set R3
  measurable : MeasurableSet domain
  target : R3 → R3
  map : Measurable target

variable (F G : Flight) (R p : ℝ)

def window (y : R3) := {v ∈ F.domain | dist y (F.target v) < 2*p}

def load (y : R3) := (velocities R).real (window F p y)

def close := {a : Pair | dist (F.target a.1) (G.target a.2) ≤ p ∧
    a.1 ∈ F.domain ∧ a.2 ∈ G.domain}

def shared := {a : Pair × R3 | a.1.1 ∈ window F p a.2 ∧ a.1.2 ∈ window G p a.2}

theorem close_meas : MeasurableSet (close F G p) :=
  (measurableSet_le ((F.map.comp measurable_fst).dist
    (G.map.comp measurable_snd)) measurable_const).inter (F.measurable.prod G.measurable)

theorem shared_meas : MeasurableSet (shared F G p) := by
  change MeasurableSet ({a : Pair × R3 | a.1.1 ∈ window F p a.2} ∩
    {a : Pair × R3 | a.1.2 ∈ window G p a.2})
  apply MeasurableSet.inter
  · exact (F.measurable.preimage measurable_fst.fst).inter
      (measurableSet_lt (measurable_snd.dist (F.map.comp measurable_fst.fst)) measurable_const)
  · exact (G.measurable.preimage measurable_fst.snd).inter
      (measurableSet_lt (measurable_snd.dist (G.map.comp measurable_fst.snd)) measurable_const)

theorem shared_sub (a : Pair) :
    Prod.mk a ⁻¹' shared F G p ⊆ ball (F.target a.1) (2*p) :=
  fun _ h => h.1.2

theorem shared_finite (hp : 0 < p) :
    ((pairs R).prod volume) (shared F G p) ≠ ⊤ := by
  rw [Measure.prod_apply (shared_meas ..)]
  apply ne_of_lt
  have g (a : Pair) :
      volume (Prod.mk a ⁻¹' shared F G p) ≤ volume (ball (0:R3) (2*p)) := by
    apply (measure_mono (shared_sub F G p a)).trans
    rw [volume_ball_R3 _ (by positivity : 0 ≤ 2*p),volume_ball_R3 (0:R3) (by positivity : 0 ≤ 2*p)]
  exact lt_of_le_of_lt (lintegral_mono g)
    (by rw [lintegral_const]; exact ENNReal.mul_lt_top measure_ball_lt_top (measure_lt_top _ _))

theorem overlap_integral (hp : 0 < p) :
    Integrable (fun y => load F R p y * load G R p y) ∧
    (∫ a, fibre volume (shared F G p) a ∂pairs R) =
      ∫ y, load F R p y * load G R p y := by
  have h := shared_finite F G R p hp
  have v := fibre_reverse (shared_meas ..) h
  have e (y : R3) : (pairs R).real ((fun a => (a,y)) ⁻¹' shared F G p) =
      load F R p y * load G R p y := measureReal_prod_prod (window F p y) (window G p y)
  simp_rw [e] at v
  exact ⟨v.1,(fibre_fubini (shared_meas ..) h).2.symm.trans v.2⟩

theorem lower (hp : 0 < p) (a : Pair) :
    (close F G p).indicator (fun _ => p^3 * unitBallVolumeR3) a ≤
      fibre volume (shared F G p) a := by
  by_cases h : a ∈ close F G p
  · rw [indicator_of_mem h,← volume_real_ball_R3 (F.target a.1) hp.le]
    have m : volume (Prod.mk a ⁻¹' shared F G p) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (shared_sub ..)) measure_ball_lt_top).ne
    refine measureReal_mono ?_ m
    intro y hy
    have d := mem_ball.mp hy
    exact ⟨⟨h.2.1,by simpa using (show dist y (F.target a.1) < 2*p by linarith)⟩,
      ⟨h.2.2,(dist_triangle y _ _).trans_lt (by linarith [h.1])⟩⟩
  rw [indicator_of_notMem h]
  exact ENNReal.toReal_nonneg

theorem upper (hp : 0 < p) (a : Pair) :
    fibre volume (shared F G p) a ≤
      (close F G (4*p)).indicator (fun _ => (2*p)^3 * unitBallVolumeR3) a := by
  by_cases h : a ∈ close F G (4*p)
  · rw [indicator_of_mem h,← volume_real_ball_R3 (F.target a.1) (by positivity : 0 ≤ 2*p)]
    exact measureReal_mono (shared_sub ..) measure_ball_lt_top.ne
  rw [indicator_of_notMem h]
  have e : Prod.mk a ⁻¹' shared F G p = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have m : dist y (F.target a.1) < 2*p := hy.1.2
    have n : dist y (G.target a.2) < 2*p := hy.2.2
    exact h ⟨(dist_triangle_left _ _ y).trans (by linarith),hy.1.1,hy.2.1⟩
  simp [fibre,e]

theorem sandwich (hp : 0 < p) :
    (pairs R).real (close F G p) * (p^3 * unitBallVolumeR3) ≤
      (∫ y, load F R p y * load G R p y) ∧
    (∫ y, load F R p y * load G R p y) ≤
      (pairs R).real (close F G (4*p)) * ((2*p)^3 * unitBallVolumeR3) := by
  have i := (fibre_fubini (shared_meas ..) (shared_finite F G R p hp)).1
  rw [← (overlap_integral F G R p hp).2]
  constructor
  · rw [← smul_eq_mul,←integral_indicator_const _ (close_meas F G p)]
    exact integral_mono ((integrable_const _).indicator (close_meas ..)) i (lower F G p hp)
  · rw [← smul_eq_mul,←integral_indicator_const _ (close_meas F G (4*p))]
    exact integral_mono i ((integrable_const _).indicator (close_meas ..)) (upper F G p hp)

theorem unit_pos : 0 < unitBallVolumeR3 :=
  ENNReal.toReal_pos (measure_ball_pos volume (0:R3) zero_lt_one).ne' measure_ball_lt_top.ne

/-- Weighted Cauchy inequality with an arbitrary balancing parameter λ.
Both factors may differ, including their velocity restrictions. -/
theorem mixed (hp : 0 < p) {l : ℝ} (hl : 0 ≤ l) :
    2*l * (pairs R).real (close F G p) ≤
      8 * (l^2 * (pairs R).real (close F F (4*p)) + (pairs R).real (close G G (4*p))) := by
  have f := (overlap_integral F F R p hp).1
  have g := (overlap_integral G G R p hp).1
  have h := (overlap_integral F G R p hp).1
  have a := integral_mono (h.const_mul (2*l)) ((f.const_mul (l^2)).add g)
    (fun y => by dsimp; nlinarith [sq_nonneg (l * load F R p y - load G R p y)])
  simp only [Pi.add_apply] at a
  rw [integral_const_mul,integral_add (f.const_mul (l^2)) g,integral_const_mul] at a
  have b := (mul_le_mul_of_nonneg_left (sandwich F G R p hp).1
    (by positivity : 0 ≤ 2*l)).trans a
  have c := add_le_add (mul_le_mul_of_nonneg_left (sandwich F F R p hp).2
    (sq_nonneg l)) (sandwich G G R p hp).2
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos hp 3) unit_pos)
  linarith only [b.trans c]

end Overlap
end Returns
end
end CoulombR12
