import CoulombR12.FixedForce.Input

/-! Uniform phase accuracy for the same force at every retained date of the tested edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FixedForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move Returns.Force.go
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (mass impulseError)
open CoreEstimate (Input Motion ActualPair inner)
open Prescribed (spent distance)

open CoreForce (width width_pos growth bill tail)
open Marks (raw wide)
open Prescribed (Recipe)
open JumpScale (amount)
open JumpTest (center)
variable {β τ ξ ρ η χ μ : ℝ} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {d : ℝ} {cal₀ : Calibration F.base}
    {W₀ : Returns.Weights} {S : Returns.Threshold W₀ (Initial.law F.extended)}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable (nn : 1 ≤ N) (xp : 0 ≤ ξ) (tp : 0 < τ) (low : N^(-ξ) ≤ Q)

open PinMoment (pin)
open LowTree (Pin)

variable (reg : Dates.Ready cal₀ A w.p Λ d M P) (major : CrudeMark.Major cal₀ A τ n)
    (st : Strong F.base A τ ξ δ e)

variable {y : PhasePoint × RoughPin}
    (fr : Pin F S w cal₀ A Λ d M τ e.initialScale e y)
    (bd : y.2.1 ∈ Dates.band e M)
    (fees : JumpScale.Fees F w cal₀ (center cal₀ M) τ n)
    (funds₀ : Funds cal₀ (center cal₀ M) w.β τ n)

include st fr bd major fees funds₀ in
theorem compare (side : SignedFlight.Side e i j) (rec₀ : Law T n δ τ) :
    ∃ o, CoreForce.Follows F P i (CoreForce.orient o (rec₀.force (rec₀.idx
      (pin y.2.1,history P (pin y.2.1) e.left-history P (pin y.2.1) e.right))))
        (raw n (2*ξ+6*τ)) := by
  obtain ⟨f,m⟩ := CoreEstimate.match_of (fr.reg.cert e fr.iso)
  have a := input major st fr bd fees m
  have p : Funds cal₀ (center cal₀ M) w.β τ P.N := by rw [fr.reg.size];exact funds₀
  have q : P.N^(-ξ) ≤ f.Q := by rw [m.speed];exact st.fast
  have u := fr.control.direct e 1 _ zero_lt_one ((one_mul _).le.trans st.upper)
  have b := amount_le st.regime.nonneg st.regime.tp q p
  have ss : f.ss ≤ 1 := by
    rw [JumpTest.nextPeak m]
    exact (fr.reg.facts _ st.ordinary st.iso).cap.trans
      (Real.rpow_le_one_of_one_le_of_nonpos p.large (by linarith [A.pp]))
  have h := follow st.regime p a q u b ss side
  rw [fr.reg.size] at h
  exact h rec₀

end
end CoulombR12.FixedForce
