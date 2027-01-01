import CoulombR12.Endpoint.Nonzero

/-! Uniform nonvanishing on bounded launch ranges in both time orders. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Endpoint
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
open Exceptional (blockB axis axis_norm)
open Shooting (speed rank)
open Directional (constant Nonnegative)
open Variation (X scale constantD)
attribute [local irreducible] Density.J Directional.m
set_option synthInstance.maxSize 8192

open Returns (Observation Launch pos lag Test hit)
abbrev Times := ℝ × ℝ

def timeSet (T d : ℝ) : Set Times :=
  (Icc 0 T ×ˢ Icc 0 T) ∩ {q | d ≤ |q.2-q.1|}

def boxes (T R d : ℝ) : Set (Times × PhasePoint) :=
  timeSet T d ×ˢ (closedBall 0 R ×ˢ closedBall 0 R)

theorem timeCompact (T d : ℝ) : IsCompact (timeSet T d) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_snd.sub continuous_fst).abs)

lemma nonzero_pair (q : Nonnegative P T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (ne : b ≠ a) (z : PhasePoint) : blockB P a b z ≠ 0 := by
  rcases ne.lt_or_gt with h|h
  · intro e
    apply nonzero hb.1 h ha.2 le_rfl q (P.move a b z)
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℝ
    intro w
    have i := Shooting.pairing P ha hb z w v
    rw [e] at i
    change ⟪(0:R3),v⟫ = _ at i
    change _ = ⟪w,(0:R3)⟫
    rw [inner_zero_left] at i
    rw [inner_zero_right]
    linarith
  exact nonzero ha.1 h hb.2 le_rfl q z

lemma positive_rank (q : Nonnegative P T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (ne : b ≠ a) (z : PhasePoint) : 1 ≤ rank (blockB P a b z) := by
  have k := nonzero_pair q ha hb ne z
  have u : ∃ v, blockB P a b z v ≠ 0 :=
    by_contra fun h => k (ContinuousLinearMap.ext fun v => by simpa using not_exists.mp h v)
  obtain ⟨v,m⟩ := u
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  exact ⟨⟨_,v,rfl⟩,fun e => m (congrArg Subtype.val e)⟩

/-- Uniform lower bound on the largest singular value up to full lag. -/
theorem largest (q : Nonnegative P T) (ht : 0 ≤ T) (R : ℝ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, d ≤ |b-a| →
    ∀ x v : R3, ‖x‖ ≤ R → ‖v‖ ≤ R → c ≤ ‖blockB P a b (x,v)‖ := by
  have co : IsCompact (boxes T R d) :=
    (timeCompact T d).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  let g (p : Times × PhasePoint) := ‖blockB P p.1.1 p.1.2 p.2‖
  have cg : Continuous g := (Variation.cont_block P ht continuous_fst.fst continuous_fst.snd
    continuous_snd).norm
  by_cases e : (boxes T R d).Nonempty
  · obtain ⟨p,h,j⟩ := co.exists_isMinOn e cg.continuousOn
    have k := nonzero_pair q h.1.1.1 h.1.1.2
      (sub_ne_zero.mp (abs_pos.mp (hd.trans_le h.1.2))) p.2
    refine ⟨_,norm_pos_iff.mpr k,fun a ha b hb t x v m n => ?_⟩
    have z : ((a,b),x,v) ∈ boxes T R d :=
      ⟨⟨⟨ha,hb⟩,t⟩,mem_closedBall_zero_iff.mpr m,mem_closedBall_zero_iff.mpr n⟩
    have y : g p ≤ g ((a,b),x,v) := j z
    exact y
  exact ⟨1,one_pos,fun a ha b hb t x v m n => False.elim (e ⟨((a,b),x,v),
    ⟨⟨ha,hb⟩,t⟩,mem_closedBall_zero_iff.mpr m,mem_closedBall_zero_iff.mpr n⟩)⟩

end
end CoulombR12.Endpoint
