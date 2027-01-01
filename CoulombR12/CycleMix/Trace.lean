import CoulombR12.CycleMix.Constants
import CoulombR12.CycleMix.Initial
import CoulombR12.CycleMix.Weak

/-! Trace and inverse-radius estimates for an actual prefix. This recovers all weak input bounds from the same bulk sample. -/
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
variable {N W H C A Q X Y J K Z R V U M F L ζ ξ z a b u v s : ℝ}

open Passages.Individual
variable {n : ℕ} {B : VlasovBackground} {D : Calibration B} {P P' : GroupSystem n}
    {w : Coordinates.Range} {b₀ : Settings} {p : LocalEdge P} {q : LocalEdge P'}
    {Λ : Finset ℝ} {d : ℝ} {I : Set ℝ}
attribute [local irreducible] Coordinates.Range.R Coordinates.Range.g

open CoulombR3.Section2.Background
open Passages.Mixed (Control)

structure History (D : Calibration B) (w : Coordinates.Range) (b₀ : Settings)
    (Λ : Finset ℝ) (d M : ℝ) (P : GroupSystem n) : Prop where
  data : Dates.Ready D b₀ w.p Λ d M P
  size : 3 ≤ n
  cash : Prices D w b₀ P.N
  z : 0 < b₀.ζ
  small : 10*b₀.a ≤ b₀.ζ/4
  room : b₀.ψ/1000 ≤ b₀.ζ
  actual : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (S : CharacteristicSample B n Ω)
    (o : Ω) (s C : ℝ), Marks.Data B S o s P w.β w.γ b₀.A C b₀.Tbar

namespace History
variable (x : History D w b₀ Λ d M P)
include x


theorem unmarked (h : ¬Marks.marked B b₀.ψ p) :
    Graph.total B b₀ p P.t₁ = boost P.N (toll P.N p.initialScale b₀.κ b₀.a)
      (gain B b₀ p P.t₁) (Dates.mass B b₀ p) := by
  rw [Graph.total,ite_eq_right h,raised,x.data.setup.real_end]
  rfl

theorem lower (h : ¬Marks.marked B b₀.ψ p) : Dates.mass B b₀ p ≤ Graph.total B b₀ p P.t₁ := by
  rw [x.unmarked h]
  exact le_max_left ..

theorem positive (p : LocalEdge P) : 0 < Graph.total B b₀ p P.t₁ :=
  x.data.setup.total_pos B b₀ p ⟨x.data.date.le,le_rfl⟩

theorem diffuse (p : LocalEdge P) : Diffuse P.N p.initialScale (cost P.N)
    (Dates.mass B b₀ p) (Repeat.radius p) P.t₁ := by
  obtain ⟨_,_,_,_,_,_,g⟩ := x.actual
  have h := x.cash
  have np := P.hN
  have b := bulkTraceConst_pos B w.β
  have a := zero_lt_one.trans_le h.strength
  have c := zero_lt_one.trans_le h.one
  have m : 0 ≤ Dates.mass B b₀ p := measureReal_nonneg
  refine ⟨fun z => floor x.data p z h.base,?_,?_⟩
  · intro y hy
    have s := inverse_radius_of_bulk (i:=p.left) (j:=p.right) g.physical x.size b₀.ap g.bulk.2.1 p.property.2.2 hy
    rw [← money x.data p] at s
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    refine s.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (h.bulk.trans (by nlinarith [h.one] : cost P.N ≤ cost P.N ^ 2)) (by positivity)))
    ring
  have s := (g.trace x.size p).2
  unfold Mixed.Inputs.Amount at s
  rw [← money x.data p, mul_div_assoc,Real.sqrt_mul a.le,← mul_assoc] at s
  have u : Real.sqrt (b₀.A * Real.log P.N) ≤ b₀.A * Real.log P.N :=
    Real.sqrt_le_iff.mpr ⟨a.le,by nlinarith [h.strength]⟩
  exact (impulse_le p x.data.setup.h0 le_rfl).trans (s.trans
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left u b.le).trans h.bulk)
      (Real.sqrt_nonneg _)))

end History

end
end CoulombR12.CycleMix
