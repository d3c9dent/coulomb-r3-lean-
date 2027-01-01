import CoulombR12.Secants.Derivative

/-! Uniform three-dimensional target estimate on the scaled annulus in both time orders. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Secants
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
open Shooting
open Exceptional (global_taylor Taylor Taylor_nn dPos dPos_deriv)
open Returns
variable {α p q R : ℝ} {h : PhasePoint}

variable {K : Set PhasePoint} {C : ℝ} {A : Param} {H : Set Vars}

def Two (P : Density T) (K : Set PhasePoint) :=
  ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, b ≠ a →
    ∀ z : PhasePoint, P.move a 0 z ∈ K → 2 ≤ rank (blockB P a b z)

def annulus : Set R3 :=
  closedBall (0:R3) 2 ∩ {ξ : R3 | 1/2 ≤ ‖ξ‖}

def box (T R : ℝ) : Set Point :=
  (Icc 0 T ×ˢ closedBall (0:PhasePoint) R ×ˢ Icc (0:ℝ) 1) ×ˢ annulus ×ˢ Icc 0 T

def marked (P : Density T) (K : Set PhasePoint) (R d : ℝ) : Set Point :=
  box T R ∩ ({q | d ≤ |q.2.2-q.1.1|} ∩ {q | P.move q.1.1 0 q.1.2.1 ∈ K})

def defect (P : Density T) (q : Point) := max q.1.2.2 ‖F P q‖

theorem compact_annulus : IsCompact annulus :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

theorem compact_marked (P : Density T) (m : IsClosed K) (R d : ℝ) :
    IsCompact (marked P K R d) := by
  have c : IsCompact (box T R) := (isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod isCompact_Icc)).prod (compact_annulus.prod isCompact_Icc)
  exact c.inter_right ((isClosed_le continuous_const
    (continuous_snd.snd.sub continuous_fst.fst).abs).inter
      (m.preimage (P.move_cont continuous_fst.fst continuous_const continuous_fst.snd.fst)))

theorem zero_rank (P : Density T) (h : Two P K) (hd : 0 < d)
    (q : Point) (hq : q ∈ marked P K R d) (e : defect P q ≤ 0) :
    3 ≤ rank (J P q) := by
  obtain ⟨⟨⟨ha,_,u⟩,⟨_,v⟩,hb⟩,k,m⟩ := hq
  have z := h _ ha _ hb (sub_ne_zero.mp (abs_pos.mp (hd.trans_le k))) _ m
  have ne : q.2.1 ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le v)
  obtain ⟨l,b⟩ := max_le_iff.mp e
  have eq : q.1.2.2 = 0 := le_antisymm l u.1
  have hf := norm_le_zero_iff.mp b
  rw [F,eq,sec_zero] at hf
  rw [J,slope,eq,zero_smul,add_zero,sec_zero]
  exact three_directions P ha hb z ne hf

theorem charts (P : Density T) (ht : 0 ≤ T) (h : Two P K) (m : IsClosed K)
    (R : ℝ) (hd : 0 < d) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ a ∈ parameters T, ∀ p : ℝ, 0 ≤ p →
    ∀ H : Set Vars, MeasurableSet H →
      (∀ y ∈ H, y ∈ domain T ∧ (a,y) ∈ marked P K R d ∧
        defect P (a,y) ≤ δ ∧ ‖F P (a,y)‖ ≤ p) →
      volume.real H ≤ C * p^3 := by
  have : (volume : Measure Vars).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact Slices.compact_volume (convex_univ.prod (convex_Icc _ _)) (compact_marked P m R d)
    (continuous_fst.snd.snd.max (cont_F P ht).norm) (derivative P) (cont_J P ht)
    (zero_rank P h hd)

end
end CoulombR12.Secants
