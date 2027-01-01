import CoulombR12.InterpolationDetails.Two

/-! The two weak-cost displays, interpolation and the graph boost on the same histories, uniformly for all large n. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InterpolationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3 Repeat Sync
open Passages Angles Graph CycleMix
variable {N W H Q X M ζ ξ a u v : ℝ}

open Passages.Individual
variable {n : ℕ} {B : VlasovBackground} {D : Calibration B} {P P' : GroupSystem n}
    {w : Coordinates.Range} {b₀ : Settings} {p : LocalEdge P} {q : LocalEdge P'}
    {Λ : Finset ℝ} {d : ℝ} {I : Set ℝ}
attribute [local irreducible] Coordinates.Range.R Coordinates.Range.g

theorem tail (B : VlasovBackground) (b₀ : Settings) :
    ∀ᶠ n : ℕ in atTop, ∀ {D : Calibration B} {w : Coordinates.Range} {Λ : Finset ℝ} {d M : ℝ}
    {P P' : GroupSystem n} (_x : History D w b₀ Λ d M P) (_y : History D w b₀ Λ d M P')
    (p : LocalEdge P) (q : LocalEdge P'), p.initialScale = q.initialScale →
    ¬Marks.marked B b₀.ψ p → ¬Marks.marked B b₀.ψ q →
    Isolated B p b₀.ε → ¬ Isolated B q b₀.ε →
    ∀ I : Set ℝ, MeasurableSet I → I ⊆ Icc 0 P.t₁ → I ⊆ Icc 0 P'.t₁ →
    (∀ t ∈ I, t ∉ History.window B b₀ p) →
    let H := CycleMix.cost P.N
    let Q := p.initialScale
    let W := Dates.mass B b₀ q
    let Y := Graph.gain B b₀ q P'.t₁
    let J := oriented P.N (Repeat.radius p) (Repeat.radius q) I
    J^2 ≤ H^4*(W/Q) ∧ J^2 ≤ H^2*Real.sqrt (Q*W) ∧
    J^2 ≤ H^(24/7:ℝ)*W*(W*Q^4)^(-(1/7:ℝ)) ∧
    H^(24/7:ℝ)*W*(W*Q^4)^(-(1/7:ℝ)) ≤ H^(25/7:ℝ)*P.N^(1/7:ℝ)*W ∧
    (P.N^(-b₀.ζ/4) < Q → J^2 ≤ H^4*(P.N^(b₀.ζ/4)*W)) ∧
    (Q ≤ P.N^(-b₀.ζ/4) →
      Y = min (P.N^(1/7:ℝ)) Q⁻¹ ∧ J^2 ≤ H^4*min (Y*W) (max Q W) ∧
      min (Y*W) (max Q W) ≤ Graph.total B b₀ q P'.t₁) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (log_pay ((2*B.C0)^2*b₀.A) 0)] with n log
  intro D w Λ d M P P' x y p q eq z z' i j I me l m away H Q W Y J
  have r := x.data.setup.pos p
  have e := y.data.size.trans x.data.size.symm
  have b := y.diffuse q
  rw [e,←eq] at b
  have a := CycleMix.small P.hN r (zero_le_one.trans x.cash.one) (x.remains z i).1 (x.tail i me l away)
  have major : (2*B.C0)^2*(b₀.A * Real.log P'.N) ≤ CycleMix.cost P'.N := by
    rw [y.data.size];simpa only [add_zero,mul_assoc] using log
  have init := uncut y q major
  rw [e,←eq] at init
  have pos : 0 < W := lt_of_le_of_ne measureReal_nonneg fun h => by
    rw [←show 0 = Dates.mass B b₀ q from h] at init
    norm_num at init
  obtain ⟨one,two⟩ := two_bounds (regular p x.data.setup.h0 le_rfl)
    (regular q y.data.setup.h0 le_rfl) me l m x.data.jump.one r pos.le x.cash.one a b
  obtain ⟨t,u⟩ := price P.hN r pos (one_pos.trans_le x.cash.one) (sq_nonneg _) init one two
  refine ⟨one,two,t,u,fun large => coarse x.data.jump.one r pos.le large one,?_⟩
  intro low
  have full : Y = ceiling P.N Q := by
    unfold Q at low ⊢
    rw [←e,eq] at low ⊢
    exact factor_full (mul_pos b₀.ep (y.data.setup.pos q)) (le_of_not_ge j) low
  have g := y.unmarked z'
  rw [e,←eq] at g
  obtain ⟨d₁,d₂⟩ := clip (ξ:=b₀.κ) x.data.jump.one r pos.le x.cash.one x.small low full init one two
  exact ⟨full,d₁,d₂.trans_eq g.symm⟩

end
end CoulombR12.InterpolationDetails
