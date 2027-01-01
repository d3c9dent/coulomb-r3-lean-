import CoulombR12.CycleMix.Off
import CoulombR12.CycleMix.Normalize
import CoulombR12.CycleMix.Pay

/-! The main part uses the physical width estimate on the intersection of the two prefixes and one cell about the minimum. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMix
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition
open Passages Angles Graph
variable {N W H C A Q X Y J K Z R V U M F L ζ ξ a b u v s : ℝ}

open Passages.Individual
variable {n : ℕ} {B : VlasovBackground} {D : Calibration B} {P P' : GroupSystem n}
    {w : Coordinates.Range} {b₀ : Settings} {p : LocalEdge P} {q : LocalEdge P'}
    {Λ : Finset ℝ} {d : ℝ} {I : Set ℝ}
attribute [local irreducible] Coordinates.Range.R Coordinates.Range.g

open CoulombR3.Section2.Background
open Passages.Mixed (Control)

namespace History
variable (x : History D w b₀ Λ d M P) (y : History D w b₀ Λ d M P')
include x

include y
variable (z : ¬Marks.marked B b₀.ψ p) (z' : ¬Marks.marked B b₀.ψ q)
    (i : Isolated B p b₀.ε)
include z z' i

theorem central (ha : 0 ≤ a) (h : a ≤ b) (hb : b ≤ min P.t₁ P'.t₁)
    (near : ∀ t ∈ Icc a b, |t-centre p| ≤ cell B.T B.L0) :
    (∫ t in Icc a b, Lag.radial p t * k P.N (Repeat.radius p) (Repeat.radius q) t) ≤
      cost P.N^2*Real.sqrt (Graph.total B b₀ p P.t₁ * Graph.total B b₀ q P'.t₁) := by
  obtain ⟨F,l,r,c,d₁,t,g,j,_⟩ := x.data.cert p i
  obtain ⟨_,_,_,_,_,_,s⟩ := y.actual
  have e := x.data.size.trans y.data.size.symm
  have n := Mixed.mixed_width_physical s.physical y.size b₀.ap (by norm_num : (0:ℝ) ≤ 2)
    s.bulk.2.1 q p F e x.data.stop ha h (hb.trans_eq (min_comm ..))
    (by rw [g]; exact near)
  dsimp only at n
  rw [←e,intervalIntegral.integral_of_le h,←integral_Icc_eq_integral_Ioc,width_eq F l,
    ←money x.data p,←money y.data q] at n
  have v : min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹) = D.lower := by
    unfold Calibration.lower Profile.qFactor Calibration.qf
    rw [c,d₁]
  rw [v] at n
  refine n.trans ((normalize x.cash.one (zero_lt_one.trans_le x.cash.strength)
    D.lp x.cash.base x.cash.low
    (CycleMix.factor x.cash x.data.jump.one F r t j)).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul (x.lower z) (y.lower z') measureReal_nonneg (x.positive p).le)) (sq_nonneg _)

theorem central_pay {a' : ℝ → ℝ} (rad : ∀ t, a' t ≤ Lag.clip B b₀ p t) :
    pay P.N (Repeat.radius p) (Repeat.radius q)
      (Icc 0 (min P.t₁ P'.t₁) ∩ window B b₀ p) a' ≤
      ENNReal.ofReal (cost P.N^2*Real.sqrt (Graph.total B b₀ p P.t₁ * Graph.total B b₀ q P'.t₁)) := by
  unfold window
  split
  swap
  · simp [pay]
  next h =>
    let l := max 0 (centre p-cell B.T B.L0)
    let u := min (min P.t₁ P'.t₁) (centre p+cell B.T B.L0)
    rw [show Icc 0 (min P.t₁ P'.t₁) ∩ Icc (centre p-cell B.T B.L0) (centre p+cell B.T B.L0) =
      Icc l u by ext; simp [l,u,and_assoc,and_left_comm,and_comm]]
    by_cases o : l ≤ u
    swap
    · simp [Icc_eq_empty_of_lt (lt_of_not_ge o),pay]
    have t : 0 ≤ l := le_max_left ..
    have b₁ : u ≤ min P.t₁ P'.t₁ := min_le_left ..
    have ne (a) (ha : a ∈ Icc l u) : |a-centre p| ≤ cell B.T B.L0 := by
      have m : centre p-cell B.T B.L0 ≤ a := (le_max_right ..).trans ha.1
      have j : a ≤ centre p+cell B.T B.L0 := ha.2.trans (min_le_right ..)
      rw [abs_le]
      constructor <;> linarith
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (central x y z z' i t o b₁ ne))
    have left := regular p x.data.setup.h0 (b₁.trans (min_le_left ..))
    have right := regular q y.data.setup.h0 (b₁.trans (min_le_right ..))
    have sub : Icc l u ⊆ Icc 0 u := Icc_subset_Icc_left t
    refine pay_bound P.hN left right measurableSet_Icc sub sub
      (fun y _ => (rad y).trans (Lag.clip_radial x.data.setup h y))
      (fun y _ => zero_le_one.trans (Lag.radial_one x.data.setup p y)) ?_
    have c : Continuous (Lag.radial p) := by unfold Lag.radial; fun_prop
    exact ((c.continuousOn.mul (Repeat.continuous P.hN left right 2)).integrableOn_compact
      isCompact_Icc).mono_set sub

end History

end
end CoulombR12.CycleMix
