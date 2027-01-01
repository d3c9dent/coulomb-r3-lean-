import CoulombR12.RankTest.Cut

/-! R12 (T), with the full ambient differential and the two velocity subblocks. -/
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

abbrev Input := R3 × Pair
abbrev Data := Input × ℝ
abbrev Point := ℝ × Data

def side (i : Bool) : Input →L[ℝ] PhasePoint :=
  (ContinuousLinearMap.fst ℝ R3 Pair).prod
    ((if i then ContinuousLinearMap.fst ℝ R3 R3 else ContinuousLinearMap.snd ℝ R3 R3).comp
      (ContinuousLinearMap.snd ℝ R3 Pair))

@[simp] lemma side_one (y : Input) : side true y = (y.1,y.2.1) := rfl
@[simp] lemma side_two (y : Input) : side false y = (y.1,y.2.2) := rfl

/-- Relative position and velocity after the two outgoing flights. -/
def rel (P : Density T) (a b : ℝ) (y : Input) :=
  P.move a b (side true y) - P.move a b (side false y)

def spatial (P : Density T) (a b : ℝ) (y : Input) :=
  (dPos P a b (side true y)).comp (side true) -
  (dPos P a b (side false y)).comp (side false)

/-- All nine launch coordinates and the observation time. -/
def linear (P : Density T) (a b : ℝ) (y : Input) :=
  column (spatial P a b y) (rel P a b y).2

def F (P : Density T) (z : Point) := (rel P z.1 z.2.2 z.2.1).1
def J (P : Density T) (z : Point) := linear P z.1 z.2.2 z.2.1

lemma first_le (P : Density T) (a b : ℝ) (y : Input) :
    rank (blockB P a b (side true y)) ≤ rank (linear P a b y) := by
  refine le_trans ?_ (rank_column (spatial P a b y) (rel P a b y).2)
  unfold rank
  apply Submodule.finrank_mono
  rintro _ ⟨w,rfl⟩
  refine ⟨(0,w,0),?_⟩
  change dPos P a b (side true y) (0,w) - dPos P a b (side false y) 0 =
    dPos P a b (side true y) (0,w)
  rw [map_zero,sub_zero]

lemma second_le (P : Density T) (a b : ℝ) (y : Input) :
    rank (blockB P a b (side false y)) ≤ rank (linear P a b y) := by
  refine le_trans ?_ (rank_column (spatial P a b y) (rel P a b y).2)
  unfold rank
  apply Submodule.finrank_mono
  rintro _ ⟨w,rfl⟩
  refine ⟨(0,0,-w),?_⟩
  change dPos P a b (side true y) 0 - dPos P a b (side false y) (-(0,w)) =
    dPos P a b (side false y) (0,w)
  rw [map_zero,map_neg,zero_sub,neg_neg]

/-- Condition (T) only uses later returns and exact incoming support. -/
def ConditionT (P : Density T) :=
  ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a < b → ∀ x v w u u' : R3,
    (x,v) ∈ tsupport (P.f a) → (x,w) ∈ tsupport (P.f a) →
    scattering v w u u' → u ≠ u' → (rel P a b (x,u,u')).1 = 0 →
      2 ≤ rank (linear P a b (x,u,u'))

theorem occupied_out (P : Density T) (h : RankTest.S P) (ha : a ∈ Icc 0 T)
    (hb : b ∈ Icc 0 T) (ne : b ≠ a)
    (m : (x,u) ∈ tsupport (P.f a) ∨ (x,u') ∈ tsupport (P.f a)) :
    2 ≤ rank (linear P a b (x,u,u')) := by
  rcases m with m|m
  · exact (RankTest.reverse P h ha hb ne (x,u) m).trans (first_le P a b (x,u,u'))
  exact (RankTest.reverse P h ha hb ne (x,u') m).trans (second_le P a b (x,u,u'))

theorem global_T (P : Density T) (h : Secants.Global P) : ConditionT P := by
  intro a ha b hb i x v w u u' _ _ _ _ _
  exact (h a ha b hb i _).trans (first_le P a b (x,u,u'))

end
end CoulombR12.ElasticRank
