import CoulombR12.LargeDeflection.Occurrence

/-! The entire switched measure of an arbitrary set, including the change of pin and both root phases. -/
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

lemma switched_union (B : VlasovBackground) (w : Coordinates.Range) (A : Graph.Settings)
    (n : ℕ) (q h : ℝ) (Y : Set Sample) (x : ℝ) :
    switched B w A n q h Y ≤ switched B w A n q h (Y ∩ {y | y.2.1 ≤ x}) +
      switched B w A n q h (Y ∩ {y | x ≤ y.2.1}) := by
  unfold switched
  rw [←mul_add]
  refine mul_le_mul_right ((measure_mono ?_).trans (measure_union_le ..)) _
  intro y hy
  exact (le_total y.2.1 x).imp (fun l => ⟨hy,l⟩) (fun l => ⟨hy,l⟩)

theorem price (b₀ : Ready F S cal₀ w A₁ M c δ n) (cp : 0 < c) (g : Fine A₁.ψ τ δ η)
    (all : ∀ y ∈ Y, Occurs F S n cal₀ w A₁ M τ c q h y) :
    switched F.base w A₁ n q h Y ≤ ENNReal.ofReal ((n:ℝ)^(-1-varpi A₁.ψ/6+η)) := by
  rcases Y.eq_empty_or_nonempty with emp|⟨y,hy⟩
  · simp [emp,switched]
  obtain ⟨qp,qu,speed,hp,level⟩ := (all y hy).bins b₀ cp
  have nn := b₀.large.funds.size
  have np : 0 < (n:ℝ) := by linarith
  have one : 1 ≤ (n:ℝ) := by linarith
  have dn := (ext_pos np F.base w.β A₁.ψ τ).le
  have short := g.ext one b₀.external
  have fit₁ := g.narrow one b₀.two (small_pos cal₀ M) b₀.small dn short speed
  have fit₂ := fit one b₀.two b₀.price dn short
  have d₀ := duration np (add_pos F.base.hT A₁.tp) b₀.span
  have sn : 0 ≤ stripLength n δ := Real.rpow_nonneg np.le _
  have rn : 0 ≤ ratio n A₁.ψ δ := Real.rpow_nonneg np.le _
  have a₀ := early_nn cal₀ w A₁ M
  have a₁ := late_nn cal₀ w A₁ M
  have ln := Real.log_nonneg one
  refine (switched_union F.base w A₁ n q h Y ((n:ℝ)^(-(1/8:ℝ)))).trans ?_
  have l := ScatterPrice.strip nn b₀.size qp hp sn d₀
    (Y:=Y ∩ {y | y.2.1 ≤ (n:ℝ)^(-(1/8:ℝ))})
    (fun y i => (all y i.1).before b₀ cp g i.2)
  have r := ElasticReading.price nn b₀.size qp hp dn b₀.large ((g.high one).trans level)
    fit₁ b₀.buffer fit₂ b₀.vol (Y:=Y ∩ {y | (n:ℝ)^(-(1/8:ℝ)) ≤ y.2.1})
    (fun y i => (all y i.1).after b₀ cp g i.2)
  refine (add_le_add l r).trans ?_
  unfold earlyRate at a₀
  unfold lateRate at a₁
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (g.sum one qp qu level a₀ a₁ b₀.fee)

end
end CoulombR12.LargeDeflection
