import CoulombR12.SpanDetails.Off

/-! Substitute the true impulse bound and chord enlargement into the same integral, with no time-order restriction and just one forced vertex. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SpanDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Initial (ud ud_pos)
variable {N C Q M p q r h R K δ α ψ ε ι τ L : ℝ} {n : ℕ}

open Passages Passages.Angles Returns
open CoulombR3.Section2.Background
open ClampedField (Scale)
attribute [local irreducible] Force.go Density.move
variable {P : GroupSystem n} {e : LocalEdge P} {B : VlasovBackground} {cal : Calibration B}
    {f : Profile P e.left e.right} {T σ C₇ a D d β η u : ℝ} {U : Force T} {A : Graph.Settings}
    {Z : Set PhasePoint} {F : FlowData a T} {S : Scale}
open CoulombR3.Section3 Lag CycleIntegral CycleTime CycleSum
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {x : V}
    {D₁ : ℝ} {ρ ω : V → ℝ} {G : Set (V → ℝ)}
set_option linter.unusedSectionVars false

open SpanPrices (chord)
open UnmarkedTable (fixedP)
variable {w : ℝ}

theorem comparison (c : Circuit V) (h : Data F C D R D₁ β η Z ρ ω G n)
    (qp : 1 ≤ Q) (l : ∀ b, ω b ≤ Q) (lo : ∀ t ∈ G, ∃ i j, D ≤ |t i-t j|)
    (H : V → Force T) (x : V) (other : ∀ i, i ≠ x → H i = 0)
    (m : CoreEstimate.Match cal f) (rn : S.n = P.N) (pn : P.N = (n:ℝ))
    (b : RetainedForce.Bin f C₇ S.c S.p S.q) (n₃ : 3 ≤ P.N)
    (wt : P.N^M ≤ w) (bill_h : Dates.mass B A e ≤ 2*P.N^M)
    (ang : angle e ≤ P.N^(-2*ι₀)) (fast : P.N^(-32*μ₁) ≤ 2*e.initialScale)
    (small : (64/S.c^2)*P.N^(-2*ι₀) ≤ 1) (unit : (H x).cost ≤ 2*S.impulse)
    (mn : 0 ≤ M) (rl : SpanPrices.floor P.N μ₁ ≤ ρ (c.after x))
    (up : SpanPrices.floor P.N μ₁ ≤ p) :
    ENNReal.ofReal (chord P.N α p (fixedP P.N μ₁) * (P.N^δ/w)) *
      bill c Z (orbits F H) ρ ω G ≤
    ENNReal.ofReal (free V Q D C R n η *
      (Real.sqrt ((1+multiplier cal A S.c P.N)^3) * P.N^(-1-M/4+δ+4*α+77*μ₁))) := by
  have ⟨j,z⟩ := costs m rn b n₃ bill_h ang fast unit
  have n₁ : 1 ≤ P.N := by linarith
  have np := P.hN
  have wp := (Real.rpow_pos_of_pos np M).trans_le wt
  have pp := (SpanPrices.base np μ₁).trans_le up
  have fee : 0 ≤ chord P.N α p (fixedP P.N μ₁) * (P.N^δ/w) := by
    unfold chord
    have k := lt_of_lt_of_le pp (le_max_left p (fixedP P.N μ₁))
    positivity
  have a : 0 < inflate V C := by linarith [raised c h.cp]
  have y : 0 < count V := by linarith [card c]
  have u : 0 < cut V D := by unfold cut;positivity [h.dp]
  have v := CycleSpeed.cap_pos (Fintype.card V) qp a u (h.fee_pos c)
  have fn : 0 ≤ free V Q D C R n η := by unfold free mult amount;positivity
  have g := SpanPrices.preCost (δ:=δ) (α:=α) n₁ up CyclePowers.positive.le wt
  have k := CyclePowers.positive
  rw [pn] at z rl n₁
  have o := off c h qp l lo H x other (j.trans small) n₁ mn (multiplier_nn ..) z rl
  rw [pn] at g fee ⊢
  refine (mul_le_mul' le_rfl o).trans ?_
  rw [← ENNReal.ofReal_mul fee,mul_left_comm]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ fn
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine (mul_le_mul_of_nonneg_right g (by positivity :
    0 ≤ (n:ℝ)^(3*M/4+3*μ₁/2))).trans ?_
  rw [← Real.rpow_add (zero_lt_one.trans_le n₁)]
  exact Real.rpow_le_rpow_of_exponent_le n₁ (by linarith)

end
end CoulombR12.SpanDetails
