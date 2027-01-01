import CoulombR12.ElasticRank.Marks

/-! Uniform neighbourhood for (S) and (T), including vanishing relative velocities. -/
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

lemma pre_at_zero (P : Density T) (ha : a ∈ Icc 0 T)
    (e : infDist (pre P (a,x) v) (occupied P) ≤ 0) : (x,v) ∈ tsupport (P.f a) := by
  have ht := ha.1.trans ha.2
  apply support_pre P ha
  exact ((compact_occupied P ht).isClosed.mem_iff_infDist_zero
    (RankTest.nonempty P ht)).mpr (le_antisymm e infDist_nonneg)

lemma limit (P : Density T) (hs : RankTest.S P) (hc : ConditionT P)
    (m : Mark) (hm : m ∈ marks T R) (e : defect P m ≤ 0) : m.1 ∈ good P := by
  rcases m with ⟨⟨a,⟨x,u,u'⟩,b⟩,v,w⟩
  obtain ⟨⟨⟨⟨ha,_,hb⟩,_⟩,ch⟩,l⟩ := hm
  obtain ⟨i,j⟩ := max_le_iff.mp e
  exact good_at P hs hc ha hb l (pre_at_zero P ha (x:=x) (v:=v) i)
    (pre_at_zero P ha (x:=x) (v:=w) j) ch

def Later (P : Density T) (K : Set PhasePoint) :=
  ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a < b → ∀ x v w u u' : R3,
    pre P (a,x) v ∈ K → pre P (a,x) w ∈ K → scattering v w u u' →
    (rel P a b (x,u,u')).1 = 0 → 2 ≤ rank (linear P a b (x,u,u'))

lemma tube_mono {r s : ℝ} (h : r ≤ s) : tube K r ⊆ tube K s := by
  rintro z ⟨y,hy,i⟩
  exact ⟨y,hy,i.trans h⟩

theorem buffer (P : Density T) (ht : 0 ≤ T) (hs : RankTest.S P) (hc : ConditionT P) :
    ∃ r : ℝ, 0 < r ∧ Secants.Two P (tube (occupied P) r) ∧
      Later P (tube (occupied P) r) := by
  obtain ⟨R,hR,B⟩ := bounded P ht
  obtain ⟨ρ,l,h⟩ := RankTest.buffer P ht hs
  obtain ⟨δ,u,g⟩ := Slices.near (compact_marks T R)
    ((good_open P ht).preimage continuous_fst) (cont_defect P).continuousOn (limit P hs hc)
  let r := min ρ (min 1 δ)
  have j : r ≤ 1 := min_le_of_right_le (min_le_left ..)
  have k : r ≤ δ := min_le_of_right_le (min_le_right ..)
  refine ⟨r,lt_min l (lt_min one_pos u),fun a ha b hb e z hz =>
    h _ ha _ hb e z (tube_mono (min_le_left ..) hz),?_⟩
  intro a ha b hb hlt x v w u u' i e ch q
  have A := B _ ha _ _ (tube_mono j i)
  have B' := B _ ha _ _ (tube_mono j e)
  rw [Prod.norm_def,max_le_iff] at A B'
  let m : Mark := ((a,(x,u,u'),b),v,w)
  have hm : m ∈ marks T R := by
    have hx : x ∈ closedBall (0:R3) (2*R) :=
      mem_closedBall_zero_iff.mpr (A.1.trans (by linarith))
    have hu : (u,u') ∈ closedBall (0:Pair) (2*R) :=
      mem_closedBall_zero_iff.mpr (out_bound A.2 B'.2 ch)
    have hv : (v,w) ∈ closedBall (0:Pair) R :=
      mem_closedBall_zero_iff.mpr (max_le A.2 B'.2)
    exact ⟨⟨⟨⟨ha,⟨hx,hu⟩,hb⟩,hv⟩,ch⟩,hlt.le⟩
  have f : defect P m ≤ δ := by
    obtain ⟨y,hy,y'⟩ := i
    obtain ⟨z,hz,z'⟩ := e
    exact max_le ((infDist_le_dist_of_mem hy).trans (y'.trans k))
      ((infDist_le_dist_of_mem hz).trans (z'.trans k))
  exact rank_at P ha hb hlt.ne' (x,u,u') (g m hm f) q

end
end CoulombR12.ElasticRank
