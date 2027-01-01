import CoulombR12.LargeDeflection.Ready

/-! An unrestricted admitting history gives either a short initial strip, including negative dates, or a full incoming half core. -/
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

open ScatterPrice (full full_nn coefficient_pos small_pos Carries)
open ElasticReading (volumeRate rate_nn After allow)

/-- The history, schedule and edge are existential. The two-edge cap is
available from the physical tree estimate (see `two`). -/
def Occurs (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended)) (n : ℕ)
    (cal : Calibration F.base) (w : Coordinates.Range) (A : Graph.Settings)
    (M τ c q h : ℝ) (y : Sample) :=
  ∃ (P : GroupSystem n) (e : LocalEdge P) (Λ : Finset ℝ) (d : ℝ),
    Trigger F S cal w A Λ d M τ c q h e y

variable (b₀ : Ready F S cal₀ w A₁ M c δ n) (cp : 0 < c)
    (g : Fine A₁.ψ τ δ η)
    (x₀ : Occurs F S n cal₀ w A₁ M τ c q h y₀)
include b₀ cp x₀

lemma Occurs.bins :
    0 < q ∧ q ≤ 1 ∧ (n:ℝ)^(-2*δ) ≤ q ∧ 0 < h ∧ (n:ℝ)^(1-5*δ) ≤ h := by
  obtain ⟨P,e,Λ,d,tr⟩ := x₀
  have z := tr.bounds cp b₀.threshold b₀.theta
  have i := z.bins P.hN (by rw [tr.reg.size];exact b₀.two) tr.speed.2 tr.height.2
  rw [tr.reg.size] at i
  exact ⟨tr.qp,tr.speed.1.trans z.speed,i.1,tr.hp,i.2⟩

include g

lemma Occurs.before (early : y₀.2.1 ≤ (n:ℝ)^(-(1/8:ℝ))) :
    Carries F S n cal₀ w A₁ M q h (tolerance n A₁.ψ δ) (external F.base w.β n A₁.ψ τ) y₀ ∧
    y₀.2.1 ∈ Icc (-((n:ℝ)^(-(1/8:ℝ)))) ((n:ℝ)^(-(1/8:ℝ))) := by
  have speed := (x₀.bins b₀ cp).2.2.1
  obtain ⟨P,e,Λ,d,tr⟩ := x₀
  have z := tr.bounds cp b₀.threshold b₀.theta
  obtain ⟨f,m⟩ := CoreEstimate.match_of (tr.reg.cert e tr.iso)
  refine ⟨⟨P,e,f,tr.data g z b₀.logs m⟩,?_,early⟩
  have l : 1 ≤ primary e := (Real.one_le_rpow (by linarith [tr.reg.setup.n₃] : 1 ≤ P.N)
    (by linarith [g.fee] : 0 ≤ 1-4*δ)).trans (z.height P.hN)
  exact (neg_le_neg (g.early (by linarith [b₀.large.funds.size]) speed b₀.md)).trans
    (tr.toFrame.early l)

lemma Occurs.after (late : (n:ℝ)^(-(1/8:ℝ)) ≤ y₀.2.1) :
    After F S n cal₀ w A₁ M q h (tolerance n A₁.ψ δ) (external F.base w.β n A₁.ψ τ) y₀ := by
  obtain ⟨P,e,Λ,d,tr⟩ := x₀
  exact tr.after g (tr.bounds cp b₀.threshold b₀.theta) b₀.logs late

end
end CoulombR12.LargeDeflection
