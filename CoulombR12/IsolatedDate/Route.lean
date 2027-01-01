import CoulombR12.IsolatedDate.Mass
import CoulombR12.IsolatedDate.Pair

/-! Select either estimate before integration, retaining one nonstar speed for the time integral. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IsolatedDate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleLocal (orbit orbit_eq zero_mem extInt run)
open CycleVisit (coast gain gp travel travel_bound)
open Returns (Force)
attribute [local irreducible] Force.go Density.move
variable {a T s t r d L C M p q D Q u v H E J B : ℝ} {n m : ℕ}
  {F : FlowData a T} {x y z w x₁ y₁ x₂ y₂ : PhasePoint} {I J₁ : R3}
open ShortFlow (width Step Room Sizes rate along factor side charge)
variable {V : Type} {i j : V} {l r₀ : List V} {b : ℝ}
  {τ P U : V → ℝ} {Z Z' Y Y' : V → PhasePoint}
open ShortBranch (Arms Band endGap trueGap rectangle chart)
open Spread (atom)
variable {a₀ : Arms V} {A₀ A₁ : Set (V → PhasePoint)} {E₀ : Set PhasePoint} {S : ℝ}
open Returns (Threshold Weights Buffered returnCondition)
open Returns.Chart (Dates Twin)
open ShortPath (integral ratio propagated coefficient)
variable {α β γ ξ η δ κ σ A N R W₁ : ℝ} {K : Set PhasePoint}
  {f : ℝ → ℝ≥0∞} {W : Weights} {μ : Measure PhasePoint} {S₀ : Threshold W μ}
  {z₀ : Twin} {e : Dates} {Δ : V → ℝ}

def allowance (M R : ℝ) := 8*(1+massFee M R+pairFee M)

lemma allowance_pos (M R : ℝ) : 0 < allowance M R := by
  unfold allowance
  positivity [mass_nonneg M R,pair_nonneg M]

lemma cap (s : Sizes C r Q) (large : C ≤ M) : r ≤ M^2 :=
  s.shape.trans ((mul_le_mul large (s.cap.trans large) s.qp.le
    (zero_lt_one.trans_le (s.cp.trans large)).le).trans_eq (sq M).symm)

lemma route (h : Wide F C m M) (mk : MeasurableSet K)
    (sub : K ⊆ closedBall (0:PhasePoint) R) (pay : PairPrice F K M d b E)
    (ep : 1 ≤ E) (rr : Sizes C r Q) (up : 0 < u) (qp : 0 < q) (an : 0 ≤ A)
    (bp : 0 < b) (bl : b ≤ L) (hn : 0 ≤ H) (delay : |s| *u ≤ L) :
    (∫⁻ w, ticket F K M d r Q L q A H w) ≤
      ENNReal.ofReal (allowance M R * E * H * shape Q A b u s) := by
  have lp := bp.trans_le bl
  have a := mass_nonneg M R
  have c := pair_nonneg M
  have e := zero_lt_one.trans_le ep
  have g := shape_pos rr.qp an bp u s
  have t : 0 ≤ 1 + massFee M R + pairFee M := by positivity
  have y : allowance M R * E * H * shape Q A b u s =
      ((1+massFee M R + pairFee M)*E*H) * (8*shape Q A b u s) := by
    unfold allowance
    ring
  rw [y]
  rcases choice rr.qp an bp up bl delay with l|l
  · refine (mass F mk sub h.mp rr.pp rr.qp lp hn d q A).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul ?_ l (by positivity) (by positivity)))
    exact mul_le_mul_of_nonneg_right ((show massFee M R ≤ 1+massFee M R+pairFee M by
      linarith only [c]).trans (le_mul_of_one_le_right t ep)) hn
  refine (pair F mk pay rr.pp (cap rr h.large) rr.qp lp bl qp an hn).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul ?_ l (by positivity [rr.qp]) (by positivity)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [a]) e.le) hn

variable [Fintype V]

def pathFee (C : ℝ) (m : ℕ) := C*coefficient C m*(C^2)^(m-1)

def amount (C q : ℝ) (U : V → ℝ) :=
  C*coefficient C (Fintype.card V)*ShortPath.ratio q U

omit [Fintype V] in
lemma path_pos (cp : 1 ≤ C) (m : ℕ) : 0 < pathFee C m := by
  unfold pathFee
  positivity [ShortPath.coeff_pos cp m,zero_lt_one.trans_le cp]

lemma amount_nn (cp : 1 ≤ C) (qp : 0 < q) (U : V → ℝ) : 0 ≤ amount C q U := by
  unfold amount ShortPath.ratio
  positivity [ShortPath.coeff_pos cp (Fintype.card V),zero_lt_one.trans_le cp]

lemma amount_le [DecidableEq V] (i : V) (h : Bounds C r Q p q b A P U) :
    amount C q U ≤ pathFee C (Fintype.card V) * U i := by
  have cp := h.star.cp
  unfold amount pathFee
  rw [mul_assoc _ ((C^2)^_) (U i),mul_comm _ (U i)]
  exact mul_le_mul_of_nonneg_left
    (remove i cp h.star.qp (fun j => (h.scale j).qp) h.big h.star.cap)
    (by positivity [zero_lt_one.trans_le cp,ShortPath.coeff_pos cp (Fintype.card V)])

end
end CoulombR12.IsolatedDate
