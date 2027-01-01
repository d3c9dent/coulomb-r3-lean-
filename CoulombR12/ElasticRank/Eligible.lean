import CoulombR12.ElasticRank.Buffer
import CoulombR12.Exceptional.Compact

/-! Compact elastic returns and the p² estimate in all outgoing coordinates and time. -/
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

def matchSet (P : Density T) (K : Set PhasePoint) : Set Mark :=
  changeSet ∩ {m | incoming P m m.2.1 ∈ K ∧ incoming P m m.2.2 ∈ K}

def eligible (P : Density T) (K : Set PhasePoint) (R : ℝ) : Set Point :=
  {q | pre P (q.1,q.2.1.1) q.2.1.2.1 ∈ K ∨
    q.1 ≤ q.2.2 ∧ ∃ vw ∈ closedBall (0:Pair) R, (q,vw) ∈ matchSet P K}

def range (P : Density T) (K : Set PhasePoint) (R d : ℝ) : Set Point :=
  box T R ∩ eligible P K R ∩ {q | d ≤ |q.2.2-q.1|}

lemma eligible_closed (P : Density T) (m : IsClosed K) (R : ℝ) :
    IsClosed (eligible P K R) := by
  have k : IsClosed (matchSet P K) :=
    change_closed.inter ((m.preimage (incoming_cont P continuous_snd.fst)).inter
      (m.preimage (incoming_cont P continuous_snd.snd)))
  have e := Exceptional.project (isCompact_closedBall (0:Pair) R) k
  exact (m.preimage (pre_cont P (continuous_fst.prodMk continuous_snd.fst.fst)
    continuous_snd.fst.snd.fst)).union ((isClosed_le continuous_fst continuous_snd.snd).inter e)

lemma compact_range (P : Density T) (m : IsClosed K) (R d : ℝ) :
    IsCompact (range P K R d) :=
  ((compact_box T R).inter_right (eligible_closed P m R)).inter_right
    (isClosed_le continuous_const (continuous_snd.snd.sub continuous_fst).abs)

theorem eligible_rank (P : Density T) (h : Secants.Two P K)
    (l : Later P K) (hd : 0 < d) (z : Point) (hz : z ∈ range P K R d)
    (e : ‖F P z‖ ≤ 0) : 2 ≤ rank (J P z) := by
  rcases z with ⟨a,⟨x,u,u'⟩,b⟩
  obtain ⟨⟨⟨ha,_,hb⟩,k⟩,i⟩ := hz
  have ne : b ≠ a := sub_ne_zero.mp (abs_pos.mp (hd.trans_le i))
  rcases k with k|⟨j,⟨v,w⟩,_,ch,t,y⟩
  · exact (h a ha b hb ne (x,u) k).trans (first_le P a b (x,u,u'))
  exact l a ha b hb (lt_of_le_of_ne j ne.symm) x v w u u' t y ch (norm_le_zero_iff.mp e)

theorem integrated (P : Density T) (ht : 0 ≤ T) (m : IsClosed K)
    (h : Secants.Two P K) (l : Later P K) (R : ℝ) (hd : 0 < d) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ a ∈ Icc 0 T, ∀ p : ℝ, 0 ≤ p → p ≤ δ →
      ∀ H : Set Data, MeasurableSet H →
      (∀ y ∈ H, (a,y) ∈ range P K R d ∧ ‖F P (a,y)‖ ≤ p) →
      volume.real H ≤ C * p^2 := by
  have haar₁ : (volume : Measure Pair).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  have haar₂ : (volume : Measure Input).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure Data).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨δ,C,k,c,g⟩ := Slices.compact_volume (convex_univ.prod (convex_Icc _ _))
    (compact_range P m R d) (cont_F P).norm (derivative P) (cont_J P ht)
    (eligible_rank P h l hd)
  refine ⟨δ,C,k,c,?_⟩
  intro a ha p hp u H hm t
  apply g a ha p hp H hm
  intro y hy
  obtain ⟨r,s⟩ := t y hy
  exact ⟨⟨mem_univ _,r.1.1.2.2⟩,r,s.trans u,s⟩

end
end CoulombR12.ElasticRank
