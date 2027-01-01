import CoulombR12.Escape.Matrix

/-! Persistence of rank two with a quantitative margin on any bounded phase range. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Escape
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open Returns (growth growth_pos)
open Exceptional (blockB)
open Shooting (speed)
open RankTest (matrix)
attribute [local irreducible] Density.J
set_option synthInstance.maxSize 8192

open Critical (Gap)
open Singular (sigma)
abbrev Param := (ℝ × ℝ) × PhasePoint
def rangeSet (T R : ℝ) : Set Param :=
  (((Icc 0 T) ×ˢ (Icc 0 T)) ∩ {x | x.1 ≤ x.2}) ×ˢ closedBall 0 R
def second (P : Density T) (y : Param) := sigma (matrix P y.1.1 y.1.2 y.2) 1

theorem compact_beyond (P : Density T) (sp : 0 < S) (sT : S ≤ T)
    (h : Gap P) (q : Directional.Nonnegative P S) (rp : 0 < R) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ y ∈ rangeSet T R, y.1.2 ≤ S+ε → c ≤ second P y := by
  have k : IsCompact (rangeSet T R) :=
    ((isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_fst continuous_snd)).prod (isCompact_closedBall ..)
  have u : Continuous (second P) :=
    Singular.continuous_second.comp (RankTest.matrix_cont P (sp.le.trans sT)
      continuous_fst.fst continuous_fst.snd continuous_snd)
  let W := {y : Param | 0 < second P y}
  have o : IsOpen W := isOpen_lt continuous_const u
  have j : ∀ y ∈ rangeSet T R, y.1.2-S ≤ 0 → y ∈ W := by
    rintro ⟨⟨a,b⟩,z⟩ ⟨⟨⟨ha,hb⟩,l⟩,_⟩ d
    have m : b ≤ S := sub_nonpos.mp d
    exact (Singular.positive _).mpr (Critical.rank_at h sT q ⟨ha.1,l.trans m⟩ ⟨hb.1,m⟩ l z)
  have g : Continuous (fun y : Param => y.1.2-S) := continuous_fst.snd.sub continuous_const
  obtain ⟨ε,e,p⟩ := Slices.near k o g.continuousOn j
  let V := rangeSet T R ∩ {y : Param | y.1.2-S ≤ ε}
  have cv : IsCompact V := k.inter_right (isClosed_le g continuous_const)
  have a := left_mem_Icc.mpr (sp.le.trans sT)
  have y : ((0,0),0) ∈ V :=
    ⟨⟨⟨⟨a,a⟩,show (0:ℝ) ≤ 0 from le_rfl⟩,mem_closedBall_self rp.le⟩,(sub_nonpos.mpr sp.le).trans e.le⟩
  obtain ⟨w,b,m⟩ := cv.exists_isMinOn ⟨_,y⟩ u.continuousOn
  exact ⟨ε,_,e,p _ b.1 b.2,fun v hv he => m (show v ∈ V from ⟨hv,by
    change v.1.2-S ≤ ε; linarith⟩)⟩

end
end CoulombR12.Escape
