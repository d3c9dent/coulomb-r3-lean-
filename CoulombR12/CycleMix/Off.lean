import CoulombR12.CycleMix.Conversion
import CoulombR12.CycleMix.Both
import CoulombR12.CycleMix.Remainder

/-! Separate payment of the off-window integral for an isolated and a nonisolated second history. -/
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
variable (eq : p.initialScale = q.initialScale)
    (z : ¬Marks.marked B b₀.ψ p) (z' : ¬Marks.marked B b₀.ψ q)
    (i : Isolated B p b₀.ε)
    (me : MeasurableSet I) (l : I ⊆ Icc 0 P.t₁) (m : I ⊆ Icc 0 P'.t₁)
    (away : ∀ t ∈ I, t ∉ window B b₀ p)

include eq z z' i me l m away

theorem strong_tail (j : Isolated B q b₀.ε)
    (h : Graph.total B b₀ p P.t₁ = Dates.mass B b₀ p) :
    Lag.limit B b₀ p * (∫ t in I, k P.N (Repeat.radius p) (Repeat.radius q) t) ≤
      4*cost P.N^2*Real.sqrt (Graph.total B b₀ p P.t₁ * Graph.total B b₀ q P'.t₁) := by
  have pn := x.positive p
  have qn := y.positive q
  have r := x.data.setup.pos p
  have a := x.tail i me l away
  have b := y.everywhere j me m
  have e := y.from_mass j
  rw [y.data.size.trans x.data.size.symm,←eq] at b e
  have c := two P.hN (regular p x.data.setup.h0 le_rfl) (regular q y.data.setup.h0 le_rfl)
    me l m r a b
  have s := Real.one_le_rpow x.data.jump.one x.z.le
  have g := scale_cancel r pn.le qn.le (zero_le_one.trans x.cash.one)
    a.nonneg b.nonneg s (h.le.trans (x.to_mass i))
    (e.trans (mul_le_mul_of_nonneg_left (y.lower z') (by positivity))) (x.remains z i).2
  unfold Lag.limit
  have t := zero_lt_one.trans_le s
  refine (mul_le_mul_of_nonneg_left c (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left g
    (by positivity : 0 ≤ 4*cost P.N)).trans_eq (by ring))
  ring

theorem weak_tail (j : ¬Isolated B q b₀.ε) :
    Real.sqrt (Lag.limit B b₀ p) * (∫ t in I, k P.N (Repeat.radius p) (Repeat.radius q) t) ≤
      4*cost P.N^2*Real.sqrt (Graph.total B b₀ p P.t₁ * Graph.total B b₀ q P'.t₁) := by
  have r := x.data.setup.pos p
  have a := x.tail i me l away
  have b := y.diffuse q
  have e := y.data.size.trans x.data.size.symm
  rw [e,←eq] at b
  have p₁ : p.initialScale ≤ 1 := min_le_left ..
  have t : p.initialScale ≤ P.N^(-b₀.ζ/4) →
      gain B b₀ q P'.t₁ = ceiling P.N p.initialScale := by
    rw [←e,eq]
    exact fun j' => factor_full (mul_pos b₀.ep (y.data.setup.pos q)) (le_of_not_ge j) j'
  have c := weak (ξ:=b₀.κ) (regular p x.data.setup.h0 le_rfl)
    (regular q y.data.setup.h0 le_rfl) me l m x.data.jump.one r p₁
    measureReal_nonneg x.cash.one x.z x.small t
    (CycleMix.small P.hN r (zero_le_one.trans x.cash.one) (x.remains z i).1 a) b
  have g := y.unmarked z'
  rw [e,←eq] at g
  rw [← g] at c
  have pn := x.positive p
  have np := P.hN
  refine (mul_le_mul_of_nonneg_left c (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_left_comm,← Real.sqrt_mul (by unfold Lag.limit; positivity)]
  unfold Lag.limit
  rw [← mul_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos np _).ne']

end History

end
end CoulombR12.CycleMix
