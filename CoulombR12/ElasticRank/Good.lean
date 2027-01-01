import CoulombR12.ElasticRank.Derivative

/-! An open condition containing the limiting returns, including both diagonals. -/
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

/-- On the diagonal in time we can use the normalized first block.
This yields one neighbourhood for all positive lags, however small. -/
def good (P : Density T) : Set Point :=
  {z | F P z ≠ 0 ∨ 2 ≤ rank (J P z) ∨
    2 ≤ rank (RankTest.matrix P z.1 z.2.2 (side true z.2.1))}

lemma good_open (P : Density T) (ht : 0 ≤ T) : IsOpen (good P) := by
  have c := matrix_cont P ht (continuous_fst : Continuous (@Prod.fst ℝ Data)) continuous_snd.snd
    ((side true).continuous.comp continuous_snd.fst)
  exact (isOpen_ne_fun (cont_F P) continuous_const).union
    (((open_rank 2).preimage (cont_J P ht)).union ((open_rank 2).preimage c))

lemma rank_at (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (ne : b ≠ a) (y : Input) (h : (a,y,b) ∈ good P) (e : F P (a,y,b) = 0) :
    2 ≤ rank (J P (a,y,b)) := by
  rcases h with i|j|k
  · exact (i e).elim
  · exact j
  change 2 ≤ rank (RankTest.matrix P a b (side true y)) at k
  rw [matrix_rank P ha hb ne] at k
  exact k.trans (first_le P a b y)

lemma scatter_equal (h : scattering v w u u) : v = u := by
  obtain ⟨a,b⟩ := h
  rw [sub_self,norm_zero,norm_eq_zero,sub_eq_zero] at b
  rw [← b] at a
  calc
    v = (1/2:ℝ) • (v+v) := by module
    _ = (1/2:ℝ) • (u+u) := by rw [a]
    _ = u := by module

theorem good_at (P : Density T) (hs : RankTest.S P) (hc : ConditionT P)
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (i : a ≤ b)
    (k : (x,v) ∈ tsupport (P.f a)) (l : (x,w) ∈ tsupport (P.f a))
    (f : scattering v w u u') : (a,(x,u,u'),b) ∈ good P := by
  rcases i.eq_or_lt with e|i
  · right; right
    change 2 ≤ rank (RankTest.matrix P a b (x,u))
    rw [← e,matrix_self P ha,id_rank]; norm_num
  by_cases g : F P (a,(x,u,u'),b) = 0
  · right; left
    by_cases j : u = u'
    · subst u'
      have y := scatter_equal f
      subst v
      exact occupied_out P hs ha hb i.ne' (Or.inl k)
    exact hc a ha b hb i x v w u u' k l f j g
  exact Or.inl g

theorem support_pre (P : Density T) (ha : a ∈ Icc 0 T)
    (h : pre P (a,x) v ∈ occupied P) : (x,v) ∈ tsupport (P.f a) := by
  have g := left_mem_Icc.mpr (ha.1.trans ha.2)
  have m := transport P g ha (show P.move a 0 (x,v) ∈ tsupport (P.f 0) from h)
  rw [P.inverse_move ha g] at m
  exact m

end
end CoulombR12.ElasticRank
