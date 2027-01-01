import CoulombR12.Returns.Chain
import CoulombR3.Section2.ChainHit

/-! A hit with an arbitrary observation time on the final leg.
The initial chain and each monotone continuation must be short.
A return only needs a relative length bound. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Local
variable {B : RoughSpatialField} {a T s m l c : ℝ} {F : PhasePoint → PhasePoint}

def gron (B : RoughSpatialField) (a T : ℝ) := Real.exp (max 1 B.lip * (T - (-a)))

def rev (B : RoughSpatialField) (a T : ℝ) :=
  min (1/2) ((7/15) / (gron B a T)^2)

theorem rev_spec (B : RoughSpatialField) (a T : ℝ) :
    0 < rev B a T ∧ rev B a T ≤ 1/2 ∧ (gron B a T)^2 * rev B a T ≤ 7/15 := by
  have he : 0 < gron B a T := Real.exp_pos _
  exact ⟨by unfold rev; positivity,min_le_left _ _,
    (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity : 0 < (gron B a T)^2)).mp (min_le_right _ _))⟩

def Route (B : RoughSpatialField) (c s m t : ℝ) : Prop :=
  (m ∈ uIcc s t ∧ |t-s| ≤ localTime B.lip) ∨ |t-m| ≤ c * |m-s|

theorem final_leg (small : |m-s| ≤ localTime B.lip)
    (hc : 0 ≤ c) (hcG : (gron B a T)^2 * c ≤ 7/15) (h : PhaseChain B (-a) T true s m l F)
    (hs : s ∈ Icc (-a) T) (hm : m ∈ Icc (-a) T) {t : ℝ} (ht : t ∈ Icc (-a) T)
    {g : ℝ → R3} (hg : IntegrableOn g (Icc (-a) T)) (z : PhasePoint) (x u v : R3)
    (hr : Route B c s m t) :
    let G := (B.flow hm hg).atPhase
    ((7/15 : ℝ)/(1+c)) * |t-s| * ‖u-v‖ ≤
      ‖(G (F (x,u) + z) t).1 - (G (F (x,v) + z) t).1‖ := by
  intro G
  rcases hr with ⟨ho,hl⟩ | hn
  · apply le_trans _ (local_expansion (h.join (.leg hm ht hg) z (fun _ => ho)) hl x u v)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < 1+c)).mpr (by linarith)) (abs_nonneg _)) (norm_nonneg _)
  have hp : (14 / 15 : ℝ) * |m-s| * ‖u-v‖ ≤
      ‖(F (x,u) + z).1 - (F (x,v) + z).1‖ := by
    simpa only [Prod.fst_add,add_sub_add_right_eq_sub] using local_expansion h small x u v
  have hq : ‖F (x,u) + z - (F (x,v) + z)‖ ≤
      Real.exp (max 1 B.lip * (T - (-a))) * ‖u-v‖ := by
    rw [add_sub_add_right_eq_sub,mul_comm]
    apply (h.both_lip (x,u) (x,v)).1.trans
    have h₀ : ‖((x,u) : PhasePoint)-(x,v)‖ = ‖u-v‖ := by
      change ‖((x-x,u-v) : PhasePoint)‖ = _
      simp [Prod.norm_def]
    rw [h₀,h.length_eq]
    have hK : 0 ≤ max 1 B.lip := zero_le_one.trans (le_max_left ..)
    gcongr
    exact abs_le.mpr ⟨by linarith [hm.1,hs.2],by linarith [hm.2,hs.1]⟩
  let X := fun w r => (G (F (x,w) + z) r).1
  have ini (w) : X w m = (F (x,w) + z).1 := by
    simp only [X,G,(B.flow hm hg).initial hm]
  refine later_encounter_expansion_with_step (X:=X) hc (sq_nonneg _) hcG hn ?_ ?_
  · rw [ini,ini]
    exact hp
  rw [ini,ini,sub_sub_sub_comm]
  apply le_trans (B.short_position_difference_change hm ht hg (F (x,u) + z) (F (x,v) + z))
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (Real.exp_nonneg _))
    (abs_nonneg (t-m)))
  unfold gron
  exact le_of_eq (by ring)

theorem hitcost (small : |m-s| ≤ localTime B.lip)
    (hc : 0 ≤ c) (hcG : (gron B a T)^2 * c ≤ 7/15) (h : PhaseChain B (-a) T true s m l F)
    (hs : s ∈ Icc (-a) T) (hm : m ∈ Icc (-a) T)
    {g : ℝ → R3} (hg : IntegrableOn g (Icc (-a) T)) (z : PhasePoint) (x : R3)
    {μ : Measure R3} {A : ℝ} (hA : 0 ≤ A)
    (hμ : ∀ v : R3, ∀ r : ℝ, 0 ≤ r → μ (Metric.closedBall v r) ≤ ENNReal.ofReal (A*r^2))
    {S : Set R3} {I : Set ℝ} {Z : ℝ → R3} {D p V : ℝ}
    (hp : 0 < p) (hd : p ≤ D) (hv : 0 ≤ V)
    (hi : I ⊆ Icc (-a) T) (hr : ∀ t ∈ I, Route B c s m t) :
    let X := fun u t => ((B.flow hm hg).atPhase (F (x,u) + z) t).1
    (∀ u ∈ S, ∀ t ∈ I, ∀ r ∈ I, ‖X u t - X u r‖ ≤ V * |t-r|) →
    (∀ t ∈ I, ∀ r ∈ I, ‖Z t - Z r‖ ≤ V * |t-r|) →
    μ {u | u ∈ S ∧ ∃ t ∈ I, D ≤ |t-s| ∧ ‖X u t - Z t‖ ≤ p} ≤
      ENNReal.ofReal (8 * A * ((2 + 2 * V) / ((7/15)/(1+c))) ^ 2 * (p / D)) := by
  intro X hX hZ
  exact later_encounter_measure_restricted_le (X:=X) hA hμ hp hd (by positivity : (0:ℝ) < (7/15)/(1+c)) hv
    (fun u v t ht => final_leg small hc hcG h hs hm (hi ht) hg z x u v (hr t ht)) hX hZ
end Local
end
end CoulombR12


