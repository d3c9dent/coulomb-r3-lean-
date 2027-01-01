import CoulombR12.Initial.Unconditional
import CoulombR12.Leaves.Algebra

/-! The law for a second heavy edge or a second mark, with the
common initial parent kept eligible through this integral. -/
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


def paid (F : FlowData a T) (n : ℕ) (ψ : ℝ) (J : Set PhasePoint) :=
  ∀ z, (∫⁻ w, ticketFee F n ψ J (w,z) ∂law F.extended) ≤ ENNReal.ofReal ((n:ℝ)^(-1-ud))

def paidKernel (m : MeasurableSet J) (p : paid F n ψ J) :
    Leaves.Kernel (law F.extended) where
  f := ticketFee F n ψ J
  even := ticketFee_even F n ψ J
  meas := ticketFee_meas F n ψ m
  price := ENNReal.ofReal ((n:ℝ)^(-1-ud))
  one := p

def ordinaryKernel (B : IntervalBackground) (g : Start.Kernel (original B)) :
    Leaves.Kernel (law B) where
  f z := g.f (z.2-z.1)
  even x y := by rw [← neg_sub x y,g.even]
  meas := g.meas.comp (measurable_snd.sub measurable_fst)
  price := g.price
  one x := by rw [← same_law B]; exact g.one x

def eitherEdge (m : MeasurableSet J) (p : paid F n ψ J) (ap : 0 < A) (nl : 1 ≤ (n:ℝ))
    (l : 1 ≤ Real.log (n:ℝ)) : Leaves.Kernel (law F.extended) :=
  (paidKernel m p).sum (ordinaryKernel F.extended
    (Start.badKernel (original F.extended) nl l ap (b:=Start.heavy)
    (by norm_num [Start.heavy]) (by norm_num [Start.heavy])))

theorem heavy_charge (m : MeasurableSet J) (p : paid F n ψ J) (ap : 0 < A) (nl : 1 < (n:ℝ))
    (l : 1 ≤ Real.log (n:ℝ)) (t : (y j,y i) ∈ ticket F n ψ J ∨
    Start.high (original F.extended) n A Start.heavy y i j) :
    1 ≤ (eitherEdge m p ap nl.le l).f (y j,y i) := by
  change 1 ≤ ticketFee F n ψ J (y j,y i) +
    Start.alert (original F.extended) n A Start.heavy y i j
  rcases t with h|h
  · rw [ticketFee,indicator_of_mem h]
    exact (charge_one nl.le ψ _).trans le_self_add
  · rw [Start.alert_one nl h]; exact le_add_self

theorem enough_log : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n:ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)

theorem heavy_net (B : IntervalBackground) (ap : 0 < A) :
    ∀ᶠ n : ℕ in atTop, Start.chance (original B) n A Start.heavy ≤ (n:ℝ)^(-1-ud) := by
  have nn := (Start.pay_nn (original B) ap).2
  filter_upwards [Subpower.const (3 * Start.payTail (original B) A)
    (1/10) (by norm_num),enough_log,eventually_ge_atTop (1:ℕ)] with n c l h
  have nl : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have np := zero_lt_one.trans_le nl
  have f := (div_le_self (mul_nonneg (by norm_num : (0:ℝ)≤3) nn)
    (Real.one_le_sqrt.mpr l)).trans c
  rw [Start.chance]
  apply (mul_le_mul_of_nonneg_right f (by positivity :
    0 ≤ (n:ℝ)^(-(3*(1+Start.heavy)/2)))).trans
  rw [← Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le nl (by norm_num [Start.heavy,ud])
end
end CoulombR12.Initial
