import CoulombR12.LaunchPrice.Joint
import CoulombR12.Launch.Record
import CoulombR12.Launch.Velocity

/-! Transfer the stopped parent to a Borel condition on its ordinary launch curve. Witnesses can have different prefixes. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FreeLaunch
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open LaunchTest (ordinary test event passing last buffer tolerance)
open Returns (growth growth_pos)
open Exceptional (good Curve)
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ}

def half (n : ℕ) := LaunchTest.fine n/2

/-- The two inclusions are between the occupied set and its first two
neighbourhoods. The two errors are the observation displacement and the
difference from the true launch path. -/
structure Rules (F : FlowData a T) (C : ℝ) (n : ℕ) where
  one : 1 ≤ (n:ℝ)
  cp : 1 ≤ C
  d : ℝ
  dp : 0 < d
  du : d ≤ Local.localTime F.toDensity.M
  K : Set PhasePoint
  K₁ : Set PhasePoint
  K₂ : Set PhasePoint
  L : ℝ
  D : ℝ
  δ : ℝ
  m : ℕ
  dn : 0 ≤ D
  sn : 0 ≤ δ
  closed : IsClosed K
  range : LaunchTest.Range K₁ L
  pin : buffer K K₁ (growth F.toDensity*(C*LaunchPrice.scale n))
  parent : buffer K₁ K₂ (growth F.toDensity*δ)
  fit : growth F.toDensity*(C*LaunchPrice.scale n) + C*LaunchPrice.scale n ≤ half n
  space : growth F.toDensity*δ + half n ≤ LaunchTest.fine n

variable (b₀ : Rules F C n)

namespace Rules
include b₀
lemma np : 0 < (n:ℝ) := zero_lt_one.trans_le b₀.one
lemma cp_pos : 0 < C := zero_lt_one.trans_le b₀.cp
lemma hp : 0 < half n := by
  unfold half LaunchTest.fine
  positivity [b₀.np]
lemma tp : 0 < tolerance n := by
  unfold tolerance
  positivity [b₀.np]

omit b₀
end Rules

def score (x : PhasePoint) (s : ℝ) :=
  test F.toDensity b₀.K₁ b₀.L b₀.d b₀.D b₀.m (half n) (ordinary F.toDensity x) s

def Target (z : PhasePoint) :=
  ordinary F.toDensity z ∈ good F.toDensity b₀.D (half n) b₀.m

def FollowsPrefix (x : PhasePoint) (s : ℝ) :=
  ∃ Y : Curve, ∃ b ∈ Icc 0 T, s ≤ b ∧
    (∀ u ∈ Icc 0 b, dist (ordinary F.toDensity x u) (Y u) ≤ b₀.δ) ∧
    test F.toDensity b₀.K₂ b₀.L b₀.d b₀.D b₀.m (LaunchTest.fine n) Y b ≤ tolerance n

theorem pass (h : FollowsPrefix b₀ x s) : score b₀ x s ≤ tolerance n := by
  obtain ⟨Y,b,_,sb,near,bound⟩ := h
  exact (LaunchTest.monotone _ _ _ _ _ _ _ _ sb).trans
    ((LaunchTest.test_transfer near b₀.parent b₀.space b₀.dn b₀.sn b₀.hp.le).trans bound)

lemma continuous (P : Density T) : Continuous (ordinary P) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (P.move_cont continuous_const continuous_snd continuous_fst).fst

lemma score_m : Measurable (uncurry (score b₀)) :=
  LaunchTest.measurable F.toDensity b₀.range b₀.dn b₀.d b₀.m (half n)
    ((continuous F.toDensity).comp continuous_fst) continuous_snd

lemma target_m : MeasurableSet {z | Target b₀ z} :=
  ((Exceptional.good_compact F.toDensity b₀.dn (half n) b₀.m).isClosed.preimage
    (continuous F.toDensity)).measurableSet

end
end CoulombR12.FreeLaunch
