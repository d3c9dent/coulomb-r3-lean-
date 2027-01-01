import CoulombR12.Start.Values

/-! The physical moment pays ordinary edges. A separate, much smaller
power is charged on marked edges, with both eligibility tests retained. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}

open Passages Returns
open CoulombR3.Section2.Background
variable {T R d η ε g : ℝ} {F : FlowData a T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}
open Exceptional
variable {K' : Set PhasePoint} {k : ℕ}

variable {J : Set PhasePoint} {S : Threshold W (law F.extended)}

open Passages.Individual
variable {P : GroupSystem n} {e f : LocalEdge P} {r₀ : Graph.Settings}

open CoulombR12.Opening
variable {w₀ : Sym2 (Fin n) → ℝ} {h₃ : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {J₀ : Finset (Sym2 (Fin n))} {b₀ σ : ℝ}


theorem fee_le (nl : 1 ≤ N) (p : 0 ≤ C) :
    Opening.fee N C ≤ C * N^(3*Opening.rate) := by
  apply mul_le_mul_of_nonneg_left _ p
  split
  · exact le_rfl
  exact Real.one_le_rpow nl (mul_nonneg (by norm_num) Opening.rate_pos.le)

theorem physical_fee (B : IntervalBackground) (nl : 1 ≤ N) (ap : 0 < A) (x : PhasePoint) :
    Opening.fee N (Start.weight (original B) N A x) ≤ Start.boosted (original B) N A x := by
  apply mul_le_mul_of_nonneg_left _ (Start.weight_nn nl ap _ _)
  split
  · exact Real.rpow_le_rpow_of_exponent_le nl Opening.rate_le
  exact le_rfl

theorem marked_fee (F : FlowData a T) (nl : 1 ≤ N) (d : x.1 ≠ z.1) (ψ : ℝ) :
    ENNReal.ofReal (Opening.fee N (N^(Graph.inflation (background F) ψ)/speed N x z)) ≤
      ENNReal.ofReal (N^(exponent F ψ)) * charge N ψ (x,z) := by
  have np := zero_lt_one.trans_le nl
  have q : 0 < speed N x z := (Real.rpow_pos_of_pos np _).trans_le
    (Start.floor_scale nl (norm_sub_pos_iff.mpr d) (norm_nonneg _))
  refine (ENNReal.ofReal_le_ofReal (fee_le nl (by positivity))).trans ?_
  refine le_trans ?_ (mul_le_mul_right (charge_bound nl ψ d) _)
  rw [reciprocal,← ENNReal.ofReal_mul (by positivity),exponent,Real.rpow_add np,div_eq_mul_inv,
    mul_right_comm]

theorem both_paid (m : MeasurableSet J) (p : paid F n r₀.ψ J) (nl : 1 < (n:ℝ))
    (l : 1 ≤ Real.log (n:ℝ)) (reg : regular F.extended y) (all : ∀ i, y i ∈ J)
    (e : Exact F r₀ y w₀) :
    Dominates (bothKernel m p r₀.ap nl l) y n w₀ := by
  intro i j d
  change ENNReal.ofReal (Opening.fee n (w₀ s(i,j))) ≤
    ENNReal.ofReal ((n:ℝ)^(exponent F r₀.ψ)) * ticketFee F n r₀.ψ J (y j,y i) +
      ENNReal.ofReal (Start.boosted (original F.extended) n r₀.A (y i-y j))
  rw [e i j d,amount]
  split
  next h =>
    have a : (y i,y j) ∈ ticket F n r₀.ψ J := ⟨all i,all j,h⟩
    rw [ticketFee_even,ticketFee,indicator_of_mem a]
    exact (marked_fee F nl.le (reg.2.ne d) r₀.ψ).trans le_self_add
  exact (ENNReal.ofReal_le_ofReal (physical_fee F.extended nl.le r₀.ap _)).trans le_add_self
end
end CoulombR12.Initial
