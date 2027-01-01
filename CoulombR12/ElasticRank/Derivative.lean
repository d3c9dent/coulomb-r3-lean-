import CoulombR12.ElasticRank.Condition

/-! Joint derivative in position, both outgoing velocities and observation time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ElasticRank
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Exceptional (dFlow blockA blockB dFlow_deriv dFlow_cont blockB_cont)
open Returns (growth)
open scoped RealInnerProductSpace Interval
variable {T a b s t r c d ε δ : ℝ} {x v w ξ η : R3} {z y : PhasePoint} {P : Density T}
attribute [local irreducible] Density.move
open Shooting Returns
open Exceptional (dPos)
variable {R p α : ℝ} {K : Set PhasePoint}
open RankTest
variable {u u' v' : R3} {q : Pair} {w₁ w₂ : R3} {p₁ p₂ : ℝ}
set_option maxHeartbeats 430000
attribute [local irreducible] rank RankTest.matrix

variable {X : Type*} [TopologicalSpace X]

lemma dpos_cont (P : Density T) (ht : 0 ≤ T) {a b : X → ℝ} {z : X → PhasePoint}
    (ca : Continuous a) (cb : Continuous b) (cz : Continuous z) :
    Continuous fun x => dPos P (a x) (b x) (z x) := by
  apply continuous_clm_apply.mpr
  intro h
  exact (dFlow_cont P ht ca cb cz (continuous_const (y:=h))).fst

lemma rel_cont (P : Density T) {a b : X → ℝ} {z : X → Input}
    (ca : Continuous a) (cb : Continuous b) (cz : Continuous z) :
    Continuous fun x => rel P (a x) (b x) (z x) :=
  (P.move_cont ca cb ((side true).continuous.comp cz)).sub
    (P.move_cont ca cb ((side false).continuous.comp cz))

lemma spatial_cont (P : Density T) (ht : 0 ≤ T) {a b : X → ℝ} {z : X → Input}
    (ca : Continuous a) (cb : Continuous b) (cz : Continuous z) :
    Continuous fun x => spatial P (a x) (b x) (z x) :=
  ((dpos_cont P ht ca cb ((side true).continuous.comp cz)).clm_comp
    (continuous_const (y:=side true))).sub
  ((dpos_cont P ht ca cb ((side false).continuous.comp cz)).clm_comp
    (continuous_const (y:=side false)))

theorem cont_F (P : Density T) : Continuous (F P) :=
  (rel_cont P continuous_fst continuous_snd.snd continuous_snd.fst).fst

theorem cont_J (P : Density T) (ht : 0 ≤ T) : Continuous (J P) := by
  apply continuous_clm_apply.mpr
  intro w
  exact ((spatial_cont P ht continuous_fst continuous_snd.snd continuous_snd.fst).clm_apply
    (continuous_const (y:=w.1))).add ((continuous_const (y:=w.2)).smul
      (rel_cont P continuous_fst continuous_snd.snd continuous_snd.fst).snd)

lemma d_spatial (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (y : Input) :
    HasFDerivAt (fun z => (rel P a b z).1) (spatial P a b y) y :=
  ((Exceptional.dPos_deriv P ha hb (side true y)).comp y (side true).hasFDerivAt).sub
    ((Exceptional.dPos_deriv P ha hb (side false y)).comp y (side false).hasFDerivAt)

lemma d_time (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (y : Input) :
    HasDerivWithinAt (fun r => (rel P a r y).1) (rel P a b y).2 (Icc 0 T) b := by
  have h (z : PhasePoint) : HasDerivWithinAt (fun t => (P.move a t z).1)
      (P.move a b z).2 (Icc 0 T) b := (move_deriv P ha hb z).fst
  exact (h (side true y)).sub (h (side false y))

def domain (T : ℝ) : Set Data := univ ×ˢ Icc 0 T

theorem derivative (P : Density T) (a : ℝ) (ha : a ∈ Icc 0 T)
    (y : Data) (hy : y ∈ domain T) :
    HasFDerivWithinAt (fun w => F P (a,w)) (J P (a,y)) (domain T) y :=
  Slices.joint (F:=fun w => F P (a,w)) (J:=fun w : Data => spatial P a w.2 w.1)
    (fun x _ ht => d_spatial P ha ht x)
    (spatial_cont P (ha.1.trans ha.2) continuous_const continuous_snd continuous_fst)
    (d_time P ha hy.2 y.1)

end
end CoulombR12.ElasticRank
