import CoulombR12.TwoIntegral.FixedCost

/-! Uniform freezing cost with the exact two branches of D_M. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open TreeVolume
open Passages Passages.Angles
open CoulombR3.Section3.TwoChords hiding Model Scene
open TwoChords.CoreGraph SimpleGraph Section2.Sync
open TwoChords.Residence (base thin thick Moves)
open CoulombR3.Section4.Marginal (Free)
open VelocityTest Reduction
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open CoulombR12.ShortRank (Model Scene)
open CoulombR12.PairKernel (Admit Conclusion Regime Dyadic Speed Tight)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {n k : ℕ} {a σ E C K H D Z M μ Q R d t W N : ℝ}
    {P : GroupSystem n} {A : Graph.Settings} {F : FlowData a σ} {w : Coordinates.Range}
    {X Y : ℝ → PhasePoint} {O : Set (Fin n)} {o : Option (LocalEdge P)}
    {V : Type} [Fintype V] [DecidableEq V] {G B : SimpleGraph V}
    {S : Finset V} {i j x y z : V} {u : V → Fin n}
    {L : V → ℝ → PhasePoint} {τ : Sym2 V → ℝ} {e f : Sym2 V}
    {J : V → PhasePoint} {gain : Bool}

variable {b : Scales V E} {s : ℝ} {J₀ : Anchor.Pair} {f : Integrand V} {l : G.Walk x x}

def highPrice (F : FlowData a σ) (C K : ℝ) (k : ℕ) : ℝ≥0∞ :=
  4 * ENNReal.ofReal (ShortRank.Model.price (Monitor.clock F) K)^k *
    ENNReal.ofReal (C * (2*C)^2)

lemma highPrice_fin (F : FlowData a σ) (C K : ℝ) (k : ℕ) :
    highPrice F C K k ≠ ⊤ := by
  unfold highPrice
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    ENNReal.ofReal_ne_top

lemma high_factor (cp : 1 ≤ C) (pn : 1 ≤ (n:ℝ)) (pq : 0 < Q) :
    ENNReal.ofReal (C * expansion n (tier M)) *
        ENNReal.ofReal (2*C/Q/thin μ₁ n)^2 =
      ENNReal.ofReal (C*(2*C)^2) * ENNReal.ofReal (DM n M / (thin μ₁ n * Q)^2) := by
  have nc := zero_lt_one.trans_le cp
  have b : 0 < thin μ₁ n := Real.rpow_pos_of_pos (zero_lt_one.trans_le pn) _
  have d := (expansion_one pn (tier M))
  rw [expansion_eq] at d
  have dp := zero_lt_one.trans_le d
  rw [expansion_eq,←ENNReal.ofReal_pow (by positivity),
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma high_bound (c : Uniform F w A E C n) (r : Level n μ₁ E C K (2*C/Q))
    (pq : 0 < Q) (g : Twice G) (e : G.Adj i j) (z : Cover F G b)
    (count : Fintype.card V ≤ k) (h : High F w A n G i j M Q b R s J₀ f) :
    highIntegral G i j f ≤ highPrice F C K k *
      ENNReal.ofReal (DM n M / (thin μ₁ n * Q)^2) := by
  have q : C/Q ≤ 2*C/Q := div_le_div_of_nonneg_right (by linarith [r.one]) pq.le
  have y := frozen_cost c r q g e z h
  have a := (r.model b (tier M)).bill_one (Monitor.clock F)
  have l : (rest i j).card ≤ k := (Finset.card_le_univ _).trans count
  apply y.trans
  unfold ShortRank.Model.allowance highPrice
  rw [mul_assoc (4 * _^k),←high_factor r.one r.n₁ pq]
  rw [mul_assoc (4 * _^(rest i j).card)]
  exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_right₀ a l)) le_rfl

end
end CoulombR12.TwoIntegral
