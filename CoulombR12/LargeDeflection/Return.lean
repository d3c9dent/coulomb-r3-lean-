import CoulombR12.LargeDeflection.Neighbors

/-! At first occurrence the unmarked test must be U₂. Extract its distant visit and the actual pin data. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LargeDeflection
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}

open SignedFlight (start)
open Repeat (impulse)
variable {cal₀ : Calibration F.base}
open CoreEstimate (Input Journey Match speedCost debit)
open Scattering (halfCore)
open ScatteredPair (Wside highPin tailCost driftCost)
open Returns (growth growth_pos Threshold Weights)
open JumpReading (lift)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
  {x y : PhasePoint} {η L₁ c₁ ρ E : ℝ}
variable {k : Bool}
variable {ξ : ℝ}
open PinMoment (pin)
open TreeVolume (pre scale infR spanR boundsR)
open PinDensity (scaleP)
open KeplerVolume (Sample)
open LaunchReading (threshold Weak tests enlargement rate)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {Y : Set Sample} {y₀ : Sample}
open ElasticEnergy (bound seed inside Buffer)
open Returns (Seed)
open ScatterPrice (Data center center_one small c₂)
variable {α τ d ψ ω γ : ℝ} {Λ : Finset ℝ}
variable {v₀ Z J U : ℝ}
open ScatterPrice (switched coefficient)
open PlainJump (Frame)
open Passages.Marks (low weight noMark marked)

variable (tr : Trigger F S cal₀ w A₁ Λ d M τ c q h e y₀)
    (g : Fine A₁.ψ τ δ η)
    (b₀ : Dominant P.N δ e.initialScale (primary e))
    (lg : PairStage.Log cal₀ A₁ n δ)
include tr g b₀ lg

lemma Trigger.only_product :
    primary e * secondary e (cell F.base.T F.base.L0) = P.N^(varpi A₁.ψ) := by
  have big : 1 < P.N := by linarith [tr.reg.setup.n₃]
  have cap := (tr.reg.facts e tr.off tr.iso).product
  refine le_antisymm cap ?_
  rcases tr.event with ⟨_,hi⟩|hi|⟨⟨j,adj,hi⟩,_⟩
  · exact False.elim ((g.miss big b₀ cap).not_ge hi)
  · exact hi
  rw [(Marks.wt_cont tr.reg.setup.h0 (show 0 < T from F.base.hT) A₁.tp A₁.ap tr.reg.setup.n₃ j).2] at hi
  exact False.elim ((Real.rpow_lt_rpow_of_exponent_lt big
    (show A₁.ψ/4 < A₁.ψ/2 by linarith [A₁.pp])).not_ge
      (hi.trans (tr.neighbors g b₀ lg j adj)))

lemma Trigger.visit (m : Match cal₀ f) :
    ∃ t ∈ Icc 0 P.t₁, f.lag/2 ≤ |t-y₀.2.1| ∧
      P.r e.left e.right t ≤ tolerance n A₁.ψ δ := by
  have nn : 1 ≤ P.N := by linarith [tr.reg.setup.n₃]
  have h : P.N^(-2*exponent A₁.ψ δ) ≤ f.ss := by
    rw [JumpTest.nextPeak m]
    exact g.again nn b₀ (tr.only_product g b₀ lg).ge
  obtain ⟨t,ht,far,close⟩ := JumpArc.visits y₀.2.1 f nn g.ep h
  refine ⟨t,ht,far,close.trans ?_⟩
  rw [m.speed,←tr.reg.size]
  exact g.width nn b₀.fast

lemma Trigger.data (m : Match cal₀ f) : Data F S cal₀ w A₁ M q h
    (tolerance n A₁.ψ δ) (external F.base w.β n A₁.ψ τ) f y₀ := by
  refine ⟨m,tr.reg.size,tr.act,tr.start,by rw [m.speed];exact tr.speed,
    by rw [JumpTest.height m];exact tr.height,tr.time,tr.raw,tr.root,tr.relative,?_,?_⟩
  · rw [m.speed,←tr.reg.size]
    exact g.floor (by linarith [tr.reg.setup.n₃]) b₀.fast
  have l := tr.control.external e (A₁.ψ/4) (by linarith [A₁.pp]) (tr.neighbors g b₀ lg)
  rw [show A₁.ψ/4/2 = A₁.ψ/8 by ring] at l
  rw [←tr.reg.size]
  refine l.trans (le_mul_of_one_le_left ?_ one_le_two)
  exact mul_nonneg (Marks.const_pos ..).le (Real.rpow_nonneg P.hN.le _)

lemma Trigger.after (late : (n:ℝ)^(-(1/8:ℝ)) ≤ y₀.2.1) :
    ElasticReading.After F S n cal₀ w A₁ M q h (tolerance n A₁.ψ δ)
      (external F.base w.β n A₁.ψ τ) y₀ := by
  have nn : 1 ≤ P.N := by linarith [tr.reg.setup.n₃]
  obtain ⟨f,m⟩ := CoreEstimate.match_of (tr.reg.cert e tr.iso)
  refine ⟨P,e,f,tr.data g b₀ lg m,?_,?_,tr.visit g b₀ lg m⟩
  · rw [JumpTest.nextPeak m]
    exact (tr.reg.facts e tr.off tr.iso).cap.trans
      (Real.rpow_le_one_of_one_le_of_nonpos nn (by linarith [A₁.pp]))
  rw [m.speed]
  rw [←tr.reg.size] at late
  exact (g.strip nn b₀.fast).trans late

end
end CoulombR12.LargeDeflection
