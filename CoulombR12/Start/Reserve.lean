import CoulombR12.Start.Pay

/-! A simultaneous Markov estimate over all recorded trees, for the
same original sample. No resampling after the launch test. -/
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

variable {r₁ : Coordinates.Range} {δ : ℝ}


structure Reserve (F : FlowData a T) (u : Graph.Settings) (k : ℕ) (δ : ℝ)
    (J : Set PhasePoint) (y : State n) : Prop where
  m : MeasurableSet J
  p : paid F n u.ψ J
  nl : 1 < (n:ℝ)
  l : 1 ≤ Real.log (n:ℝ)
  low : Leaves.cover (bothKernel m p u.ap nl l) (Fin n) k y < ENNReal.ofReal ((n:ℝ)^(1+δ))

theorem reserve_law (F : FlowData a T) (u : Graph.Settings) (k : ℕ)
    (p : fineMark u.ψ) (room : exponent F u.ψ < ud) (dp : 0 < δ)
    (S : Threshold W (law F.extended)) (c : ℝ) (U : ℕ → Set PhasePoint)
    (r : ∀ᶠ n in atTop, Region F S c n (U n)) :
    High F.extended (fun n => Reserve F u k δ (U n)) := by
  let C := constant F.extended u.A
  have cp : 0 < C := constant_pos _ u.ap
  refine (Decay.power (Start.graphFee_pos k).le dp).mono ?_
  filter_upwards [r,net F p S c,enough_log,eventually_gt_atTop (1:ℕ),log_room room,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2*Start.labelRate k*C))] with n v t l b g z
  have nl : 1 < (n:ℝ) := by exact_mod_cast b
  have np := zero_lt_one.trans nl
  have lp := Real.log_pos nl
  have x : paid F n u.ψ (U n) := t v
  let K := bothKernel v.meas x u.ap nl l
  have y : K.price ≤ ENNReal.ofReal (C/(n*Real.log (n:ℝ))) :=
    kernel_price v.meas x u.ap nl l g
  have fit : Start.labelRate k * n * (C/(n*Real.log (n:ℝ))) ≤ 1/2 := by
    change 2*Start.labelRate k*C ≤ Real.log (n:ℝ) at z
    field_simp
    linarith
  have fee := Leaves.probability K nl.le k (by positivity) y fit δ
  have sub : {y : State n | ¬Reserve F u k δ (U n) y} ⊆
      {y : State n | ENNReal.ofReal ((n:ℝ)^(1+δ)) ≤ Leaves.cover K (Fin n) k y} :=
    fun _ a => le_of_not_gt fun ll => a ⟨v.meas,x,nl,l,ll⟩
  exact (measure_mono sub).trans fee

theorem Reserve.below (t : Reserve F r₀ k δ J y) (reg : regular F.extended y)
    (all : ∀ i, y i ∈ J) (e : Exact F r₀ y w₀) (nn : ∀ i, 0 ≤ w₀ i) :
    Opening.bound w₀ n k < (n:ℝ)^(1+δ) := by
  have a := both_paid t.m t.p t.nl t.l reg all e
  exact lt_of_not_ge fun h => t.low.not_ge ((ENNReal.ofReal_le_ofReal h).trans
    (envelope_le (Nat.cast_nonneg _) nn a k))
end
end CoulombR12.Initial
