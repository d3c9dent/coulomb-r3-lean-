import CoulombR12.Initial.Free
import CoulombR12.Initial.Two

/-! Uniform launch budget for the large-speed part of the
conditional forecast calculation. -/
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


def probe (n : ℕ) := 100 * LaunchTest.fine n

theorem probe_pos (np : 0 < (n:ℝ)) : 0 < probe n := by
  unfold probe LaunchTest.fine
  positivity

structure Parent (F : FlowData a T) (K K' : Set PhasePoint) (L D : ℝ)
    (k n : ℕ) (z : PhasePoint) : Prop where
  range : LaunchTest.Range K' L
  buffer : LaunchTest.buffer K K' (probe n)
  curve : LaunchTest.ordinary F.toDensity z ∈ good F.toDensity D (probe n) k
  passes : LaunchTest.test F.toDensity K' L (lag F/2) D k (probe n)
      (LaunchTest.ordinary F.toDensity z) T ≤ LaunchTest.tolerance n

theorem fits (F : FlowData a T) (small : ψ ≤ ud) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : ℝ, (n:ℝ)^(-ud) ≤ Q →
      growth F.toDensity * (2*wide n ψ Q) + wide n ψ Q ≤ probe n := by
  let C := 2*growth F.toDensity+1
  have cp : 0 < C := by unfold C; positivity [growth_pos F.toDensity]
  have v := Subpower.const C 0.0002 (by norm_num)
  filter_upwards [v,eventually_ge_atTop (1:ℕ)] with n h hn Q q
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans_le l
  have qp := (Real.rpow_pos_of_pos np _).trans_le q
  have w : wide n ψ Q ≤ (n:ℝ)^(-(0.4992:ℝ)) := by
    apply le_of_sq_le_sq _ (Real.rpow_pos_of_pos np _).le
    rw [wide_sq np qp,← Real.rpow_mul_natCast np.le,div_le_iff₀ qp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left q (by positivity))
    rw [← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le l (by push_cast; unfold ud at *; linarith)
  calc
    _ = C * wide n ψ Q := by unfold C; ring
    _ ≤ (n:ℝ)^((0.0002:ℝ)) * (n:ℝ)^(-(0.4992:ℝ)) :=
      mul_le_mul h w (wide_pos np qp).le (by positivity)
    _ = LaunchTest.fine n := by rw [← Real.rpow_add np,LaunchTest.fine]; norm_num
    _ ≤ probe n := le_mul_of_one_le_left (Real.rpow_nonneg np.le _) (by norm_num)

def branch (F : FlowData a T) (N ψ : ℝ) (K : Set PhasePoint) (Q : ℝ) (z : PhasePoint) :=
  {w | (w,z) ∈ slice F N ψ K Q}

theorem branch_sub (F : FlowData a T) (z : PhasePoint) (n : 0 < N) (q : 0 < Q)
    (rh : 1 ≤ R) (k : K ⊆ closedBall 0 R) :
    branch F N ψ K Q z ⊆ LaunchTest.marked F.toDensity K z (lag F)
      (wide N ψ Q) (4*R*Q) :=
  fun _ h => sliced n q rh k h

end
end CoulombR12.Initial
