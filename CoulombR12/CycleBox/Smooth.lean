import CoulombR12.CycleTrace.Bound
import CoulombR3.Section3.SpreadPoint
import CoulombR12.Fan.Balls

/-! A phase observation followed by averaging on a product ball. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleBox
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V}
  {i j : V} {p q r u s t d a T : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F G : PhasePoint → PhasePoint}

def mass (p q : ℝ) := ENNReal.ofReal (content p q)

lemma cp (pp : 0 < p) (qp : 0 < q) : 0 < content p q := by
  have := IntervalBackground.unitBallVolumeR3_pos
  unfold content
  positivity

def below (p q : ℝ) (x y : PhasePoint) := dist x.1 y.1 ≤ p ∧ dist x.2 y.2 ≤ q
def room (p q : ℝ) (x : PhasePoint) := {y | below p q x y}

lemma diff : below p q x y ↔ x-y ∈ box p q := by
  simp only [box_mem,Prod.fst_sub,Prod.snd_sub,below,dist_eq_norm]
lemma rev (h : below p q x y) : below p q y x :=
  ⟨(dist_comm ..).trans_le h.1,(dist_comm ..).trans_le h.2⟩

lemma rm : MeasurableSet (room p q x) :=
  by
    rw [show room p q x = (fun y => x-y) ⁻¹' box p q from Set.ext fun _ => diff]
    exact box_m.preimage (by fun_prop)

lemma room_vol (pp : 0 ≤ p) (qp : 0 ≤ q) (x : PhasePoint) :
    volume (room p q x) = mass p q := by
  have e : room p q x = closedBall x.1 p ×ˢ closedBall x.2 q := by
    exact Set.ext fun y => ⟨fun b => rev b,fun b => rev b⟩
  have := IntervalBackground.unitBallVolumeR3_pos
  rw [e,Measure.volume_eq_prod,Measure.prod_prod,ball_eq _ pp,ball_eq _ qp,
    ← ENNReal.ofReal_mul (by positivity),mass,content]
  ring_nf

def top (p q : ℝ) := (mass (2*p) (2*q))⁻¹
def smooth (K : Set PhasePoint) (F : PhasePoint → PhasePoint) (p q : ℝ)
    (z : PhasePoint × PhasePoint) :=
  {z : PhasePoint × PhasePoint | z.1 ∈ K ∧ below (2*p) (2*q) (F z.1) z.2}.indicator
    (fun _ => top p q) z

lemma joint {X : Type} [MeasurableSpace X] {f g : X → PhasePoint}
    (m : MeasurableSet K) (mf : Measurable f) (mg : Measurable g) (h : Measurable (F ∘ f)) :
    Measurable (fun z => smooth K F p q (f z,g z)) := by
  have e : (fun z => smooth K F p q (f z,g z)) =
      (f ⁻¹' K ∩ (fun z => F (f z) - g z) ⁻¹' box (2*p) (2*q)).indicator (fun _ => top p q) := by
    funext z
    simp only [smooth,indicator,mem_inter_iff,mem_ofPred_eq,mem_preimage,diff]
  rw [e]
  exact measurable_const.indicator ((m.preimage mf).inter (box_m.preimage (h.sub mg)))

lemma smooth_m (m : MeasurableSet K) (f : Measurable F) :
    Measurable (smooth K F p q) :=
  joint m measurable_fst measurable_snd (f.comp measurable_fst)

lemma norm (pp : 0 < p) (qp : 0 < q) :
    top p q * mass (2*p) (2*q) = 1 :=
  ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (cp (by positivity) (by positivity))))
    ENNReal.ofReal_ne_top

lemma upper (K : Set PhasePoint) (F : PhasePoint → PhasePoint) (x y : PhasePoint) :
    smooth K F p q (x,y) ≤ (room (2*p) (2*q) (F x)).indicator (fun _ => top p q) y := by
  unfold smooth
  by_cases b : x ∈ K ∧ below (2*p) (2*q) (F x) y
  · rw [indicator_of_mem b, indicator_of_mem (show y ∈ room _ _ (F x) from b.2)]
  rw [indicator_of_notMem b]; exact bot_le

lemma both (m : MeasurableSet K) (f : MeasurePreserving F volume volume)
    (pp : 0 < p) (qp : 0 < q) : Both volume volume (smooth K F p q) := by
  refine ⟨smooth_m m f.measurable,?_,?_⟩
  · intro x
    let E := F ⁻¹' room (2*p) (2*q) x
    have e : MeasurableSet E := rm.preimage f.measurable
    rw [← norm pp qp,← room_vol (by positivity) (by positivity) x,
      ← f.measure_preimage rm.nullMeasurableSet,← lintegral_indicator_const e]
    refine lintegral_mono fun y => ?_
    dsimp only [smooth]
    by_cases b : y ∈ K ∧ below (2*p) (2*q) (F y) x
    · rw [indicator_of_mem b, indicator_of_mem (show y ∈ E from rev b.2)]
    rw [indicator_of_notMem b]; exact bot_le
  intro x
  rw [← norm pp qp,← room_vol (by positivity) (by positivity) (F x),←lintegral_indicator_const rm]
  exact lintegral_mono fun y => upper K F x y

end
end CoulombR12.CycleBox
