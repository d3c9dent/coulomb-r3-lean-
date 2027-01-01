import CoulombR12.ExteriorBounds.WidthMix
import CoulombR3.Section3.ExternalPaper

/-! The two extra logarithms per exceptional cycle edge do not affect the exponential base for the support. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExteriorBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Side Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)

open CycleMix (Active History)


attribute [local irreducible] Sync.size
variable {R : Rules (Fin n)} {m k : ℕ}

def base (D : Calibration B) (C : ℝ) := 4*Real.exp (4*uniformC D)*C

def startCost (T A C N : ℝ) (R k : ℕ) :=
  2 * (max 1 T)^R * (max 1 (mixed N * max 1 ((C*A*Real.log N)⁻¹)))^(2*R*k)

lemma exceptional_count {ε c T : ℝ} (he : 0 < ε) (hc : 0 < c) (R k : ℕ) :
    ∀ᶠ N : ℝ in atTop, (⌈c*Real.log N⌉₊:ℝ)*(R+1:ℝ)*
      ((2 * (max 1 T)^R * (10:ℝ)^(2*R*k)) * Real.log N ^ (8*R*k)) ≤ N^ε := by
  let K := (c+1)*(R+1:ℝ)*(2 * (max 1 T)^R * (10:ℝ)^(2*R*k))
  have kp : 0 < K := by unfold K; positivity
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), (isLittleO_log_rpow_rpow_atTop ((8*R*k+1:ℕ):ℝ) he).bound
      (inv_pos.mpr kp)] with N hn h b
  have lp := Real.log_pos hn
  have np : 0 < N := by linarith
  simp only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_pos (pow_pos lp _),
    abs_of_pos (Real.rpow_pos_of_pos np _)] at b
  have sz : (⌈c*Real.log N⌉₊:ℝ) ≤ (c+1)*Real.log N := by
    linarith [Nat.ceil_lt_add_one (mul_pos hc lp).le]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sz
    (by positivity : 0 ≤ (R:ℝ)+1)) (by positivity))
  apply le_trans _ ((le_inv_mul_iff₀ kp).mp b)
  unfold K
  rw [pow_succ]
  exact le_of_eq (by ring)


theorem count {T : ℝ} (he : 0 < ε) (hd : 0 < D₀) (ap : 0 < a) (cp : 0 < C)
    (R k : ℕ) :
    ∀ᶠ N : ℝ in atTop, (⌈D₀*Real.log N⌉₊:ℝ)*(R+1:ℝ)*startCost T a C N R k ≤ N^ε := by
  filter_upwards [exceptional_count (T:=T) he hd R k,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/(C*a))),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with N h i j
  have l := (div_le_iff₀' (mul_pos cp ap)).mp i
  have q : 1 ≤ mixed N := by
    unfold mixed CycleMix.cost
    have t : 1 ≤ Real.log N ^ 2 := by nlinarith
    nlinarith
  unfold startCost
  rw [max_eq_left (inv_le_one_of_one_le₀ l),mul_one,max_eq_right q]
  refine le_trans (le_of_eq ?_) h
  unfold mixed CycleMix.cost
  rw [mul_pow,← pow_mul,← pow_mul,show 2*(2*(2*R*k)) = 8*R*k by ring]
  ring

def score (w : Coordinates.Range) (B : VlasovBackground) (A : Settings)
    (hn : 3 ≤ n) (f : Sym2 (Fin n) → LocalEdge P) (m : ℕ) :=
  supportMass (one_le_blockCount (by exact_mod_cast hn : 3 ≤ (n:ℝ))) n A.ζ
    (Exterior.cutoff w.R m (Lag.length w)) (sums B A f P.t₁) (Graph.stamps B A hn f P.t₁)

def wordPrice (T : Twin P Q) (D : Calibration B) (w : Coordinates.Range) (A : Settings)
    (C : ℝ) (I : Full n) (M m : ℕ) :=
  startCost B.T A.A C n w.R (Lag.length w) * (base D C*A.A*Real.log n)^I.edgeSet.ncard *
    walkLn w.R I.edgeSet.ncard B.T * (((n:ℝ)^w.σ)⁻¹)^m *
      Real.sqrt (score w B A T.size (l T) M I * score w B A T.size (rgt T) M I)


end
end CoulombR12.ExteriorBounds
