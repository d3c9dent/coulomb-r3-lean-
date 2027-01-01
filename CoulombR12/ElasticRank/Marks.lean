import CoulombR12.ElasticRank.Good

/-! A compact range covering all scattering data near the initial support. -/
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

theorem bounded (P : Density T) (ht : 0 ≤ T) :
    ∃ R : ℝ, 0 < R ∧ ∀ a ∈ Icc 0 T, ∀ x v : R3,
      pre P (a,x) v ∈ tube (occupied P) 1 → ‖((x,v):PhasePoint)‖ ≤ R := by
  have k := isCompact_Icc (a:=(0:ℝ)) (b:=T) |>.prod
    (compact_tube (compact_occupied P ht) 1)
  have c : Continuous (fun y : ℝ × PhasePoint => P.move 0 y.1 y.2) :=
    P.move_cont continuous_const continuous_fst continuous_snd
  obtain ⟨R,h⟩ := k.exists_bound_of_continuousOn c.continuousOn
  refine ⟨max 1 R,lt_of_lt_of_le one_pos (le_max_left ..),?_⟩
  intro a ha x v g
  have i : ‖P.move 0 a (P.move a 0 (x,v))‖ ≤ R :=
    h (a,P.move a 0 (x,v)) ⟨ha,g⟩
  rw [P.inverse_move ha (left_mem_Icc.mpr ht)] at i
  exact i.trans (le_max_right ..)

lemma out_bound (i : ‖v‖ ≤ R) (j : ‖w‖ ≤ R) (s : scattering v w u u') :
    ‖(u,u')‖ ≤ 2*R := by
  have c : ‖u+u'‖ ≤ 2*R := by rw [← s.1]; linarith [norm_add_le v w]
  have d : ‖u-u'‖ ≤ 2*R := by rw [← s.2]; linarith [norm_sub_le v w]
  rw [Prod.norm_def]
  apply max_le
  · have h := norm_add_le (u+u') (u-u')
    rw [show u+u'+(u-u') = (2:ℝ) • u by module,norm_smul,Real.norm_of_nonneg (by norm_num)] at h
    linarith
  have h := norm_sub_le (u+u') (u-u')
  rw [show u+u'-(u-u') = (2:ℝ) • u' by module,norm_smul,Real.norm_of_nonneg (by norm_num)] at h
  linarith

abbrev Mark := Point × Pair

def incoming (P : Density T) (m : Mark) (v : R3) : PhasePoint :=
  pre P (m.1.1,m.1.2.1.1) v

def changeSet : Set Mark :=
  {m | scattering m.2.1 m.2.2 m.1.2.1.2.1 m.1.2.1.2.2}

theorem change_closed : IsClosed changeSet :=
  (isClosed_eq (continuous_snd.fst.add continuous_snd.snd)
    (continuous_fst.snd.fst.snd.fst.add continuous_fst.snd.fst.snd.snd)).inter
  (isClosed_eq (continuous_snd.fst.sub continuous_snd.snd).norm
    (continuous_fst.snd.fst.snd.fst.sub continuous_fst.snd.fst.snd.snd).norm)

theorem incoming_cont (P : Density T) {f : Mark → R3} (cf : Continuous f) :
    Continuous (fun y => incoming P y (f y)) :=
  pre_cont P (continuous_fst.fst.prodMk continuous_fst.snd.fst.fst) cf

def defect (P : Density T) (m : Mark) :=
  max (infDist (incoming P m m.2.1) (occupied P)) (infDist (incoming P m m.2.2) (occupied P))

theorem cont_defect (P : Density T) : Continuous (defect P) :=
  ((continuous_infDist_pt _).comp (incoming_cont P continuous_snd.fst)).max
    ((continuous_infDist_pt _).comp (incoming_cont P continuous_snd.snd))

def box (T R : ℝ) : Set Point :=
  Icc 0 T ×ˢ (closedBall (0:R3) R ×ˢ closedBall (0:Pair) R) ×ˢ Icc 0 T

lemma compact_box (T R : ℝ) : IsCompact (box T R) :=
  isCompact_Icc.prod (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod isCompact_Icc)

def marks (T R : ℝ) : Set Mark :=
  (box T (2*R) ×ˢ closedBall 0 R) ∩ changeSet ∩ {m | m.1.1 ≤ m.1.2.2}

theorem compact_marks (T R : ℝ) : IsCompact (marks T R) :=
  (((compact_box _ _).prod (isCompact_closedBall _ _)).inter_right change_closed).inter_right
    (isClosed_le continuous_fst.fst continuous_fst.snd.snd)

end
end CoulombR12.ElasticRank
