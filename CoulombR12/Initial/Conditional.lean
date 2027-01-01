import CoulombR12.Initial.Parent

/-! The two conditional volume bounds. One point is fixed throughout.
The improved one uses the parent test at 100 times the fine radius. -/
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


def firstFee (F : FlowData a T) (R : ℝ) :=
  LaunchTest.capConstant F.toDensity (lag F) * (4*R)^4
def secondFee (F : FlowData a T) (R : ℝ) :=
  (8*unitBallVolumeR3 * (2*growth F.toDensity) * (4*R)) / min (lag F/4) 1
def price (F : FlowData a T) (R : ℝ) :=
  max (firstFee F R) (secondFee F R)

theorem first_nn (F : FlowData a T) (R : ℝ) : 0 ≤ firstFee F R :=
  mul_nonneg (le_trans (by positivity) (le_max_right ..)) (by positivity)

theorem second_nn (F : FlowData a T) (hr : 1 ≤ R) : 0 ≤ secondFee F R := by
  unfold secondFee
  positivity [growth_pos F.toDensity,unitBallVolumeR3_nonneg,lag_pos F,zero_lt_one.trans_le hr]

theorem price_nn (F : FlowData a T) (R : ℝ) : 0 ≤ price F R :=
  (first_nn F R).trans (le_max_left ..)

theorem ordinary_cap (F : FlowData a T) (z : PhasePoint) (n : 0 < N) (q : 0 < Q)
    (rh : 1 ≤ R) (k : K ⊆ closedBall 0 R) :
    volume (branch F N ψ K Q z) ≠ ⊤ ∧ volume.real (branch F N ψ K Q z) ≤
      firstFee F R * N^(-1+2*ψ) * Q^3 := by
  have sub := branch_sub (ψ:=ψ) F z n q rh k
  have a : 0 < 4*R*Q := by positivity [zero_lt_one.trans_le rh]
  obtain ⟨m,b⟩ := LaunchTest.cap (P:=F.toDensity) (K:=K) (z:=z) (lag_pos F)
    (wide_pos (d:=ψ) n q) a (ends F)
  refine ⟨ne_top_of_le_ne_top m (measure_mono sub),
    (measureReal_mono sub m).trans (b.trans_eq ?_)⟩
  rw [wide_sq n q,firstFee]
  field_simp

theorem improved_cap (F : FlowData a T) (n₁ : 1 ≤ (n:ℝ)) (pp : 0 < ψ)
    (l : cutoff n ψ ≤ Q) (h : Q ≤ 1) (rh : 1 ≤ R) (kr : K ⊆ closedBall 0 R)
    (g : growth F.toDensity * (2*wide n ψ Q) + wide n ψ Q ≤ probe n)
    (u : Parent F K K' L D k n z) :
    volume (branch F n ψ K Q z) ≠ ⊤ ∧ volume.real (branch F n ψ K Q z) ≤
      secondFee F R * (n:ℝ)^(-1+2*ψ) * LaunchTest.tolerance n := by
  have np := zero_lt_one.trans_le n₁
  have q := (cutoff_pos np ψ).trans_le l
  have wp := wide_pos (d:=ψ) np q
  have sub := branch_sub (ψ:=ψ) F z np q rh kr
  have a : 0 < 4*R*Q := by positivity [zero_lt_one.trans_le rh]
  have b := (wide_control n₁ pp l h).2.trans
    (le_mul_of_one_le_left q.le (by linarith : 1 ≤ 4*R))
  have o : LaunchTest.buffer K K' (growth F.toDensity*(2*wide n ψ Q)) :=
    fun _ hm _ p => u.buffer _ hm _ (p.trans ((le_add_of_nonneg_right wp.le).trans g))
  obtain ⟨m,y⟩ := LaunchTest.improved (lag_pos F) wp a (ends F) b o g u.range u.curve u.passes
  have j : 0 < min (lag F/4) 1 := lt_min (by positivity [lag_pos F]) one_pos
  refine ⟨ne_top_of_le_ne_top m (measure_mono sub),(measureReal_mono sub m).trans ?_⟩
  apply le_of_mul_le_mul_left _ j
  refine y.trans_eq ?_
  rw [wide_sq np q,LaunchTest.speed,secondFee]
  field_simp

end
end CoulombR12.Initial
