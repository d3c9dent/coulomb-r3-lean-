import CoulombR12.Returns.Selected
import CoulombR12.Measured.Weight

/-! All quantitative bounds follow from fixed settings, with an iid good set at time zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Measured
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent son : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
open Successive (Budget cost Comparison Proper Moved)
open Returns (growth growth_pos growth_one)
open MarkPins (approx cutoffV Echo)
attribute [local irreducible] Density.move
variable {R P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}

open Initial (ud)
open Volume (separateFactor constant)
open Cuts (exponent)

/-- Uniform prices at all remaining marks of one decoded tree. -/
structure Ready (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (d M ε D Z v C₀ : ℝ) (k b n : ℕ)
    (J₁ : Set PhasePoint) : Prop extends Frame F w cal₀ A Λ d M ε D Z v C₀ k b n J₁ where
  first : fullFee w F cal₀ M C₀ * (n:ℝ)^blockExp F.base A v ≤ (n:ℝ)^(-ud)
  second : ∀ y : ℝ, 1 ≤ 2*y →
    ENNReal.ofReal (separateFactor cal₀ A n y) *
      (ENNReal.ofReal (constant w F.base A * Real.log n ^ 3) *
       ENNReal.ofReal (direct F A (size w cal₀) M * gain n)) ≤ saving n
  fit : ∀ Q : ℝ, Q ≤ 1 → (n:ℝ)^(-ud) < Q →
    Fast F A n Q (tolerance w F cal₀ A M C₀ n v Q)
  fees : Volume.OrdinaryFees w F.base A n

def safe (F : FlowData a σ) (n : ℕ) (J : Set PhasePoint) :=
  ∀ z ∈ J, ∃ K K' L D, J ⊆ K ∧ Initial.Parent F K K' L D 1 n z

theorem preparation (F : FlowData a σ) (cal : Calibration F.base)
    (p : Scales.Tiny w ε) (delta : w.δ' ≤ w.p.deltaStar) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ k b : ℕ,
    ∀ A : Graph.Settings, ExteriorBounds.Regime w cal A →
    ∀ {Λ : Finset ℝ} {d M : ℝ}, Dates.Slots w Λ d → 1 ≤ M →
    ∀ C₀ : ℝ, 0 ≤ C₀ → ∀ v : ℝ, Scales.maximum w ≤ v → v ≤ 1/18 →
    Tight F.base A v → ∀ᶠ n : ℕ in atTop, Graph.Terminal w D Z n →
    ∀ J : Set PhasePoint, safe F n J → Ready F w cal A Λ d M ε D Z v C₀ k b n J := by
  filter_upwards [Restore.uniform F cal p delta] with Z z D dp k b A h Λ d M sl hm C₀ cp v lo hi t
  have e : Scales.maximum w ≤ exponent A := (Scales.first_upper w 0 0).trans
    (by unfold exponent; linarith only [h.fine,A.pp])
  have g : w.γ < exponent A := by unfold exponent; linarith only [h.gamma,A.pp]
  filter_upwards [z D dp k (buffer w b) A h sl hm e g,
    tendsto_natCast_atTop_atTop.eventually (Cuts.limit w cal A
      (Restore.finalCost w F.base Z k (buffer w b) 8 (2*C₀))),
    Volume.bounded F w cal A Λ d M ε D Z delta,
    tendsto_natCast_atTop_atTop.eventually (block_saving w F cal M C₀ t),
    tendsto_natCast_atTop_atTop.eventually (separate_saving w F cal (zero_le_one.trans hm) t),
    fast_test w F cal M C₀ t ((Volume.top_pos w).le.trans lo),Volume.ordinary_fees w F.base A]
    with n u l b₁ first second fit fees term J s
  exact ⟨⟨p,(u term).1,(u term).2,l,sl,b₁ term,h.fine,hm,cp,lo,hi,s⟩,first,second,fit,fees⟩

theorem iid (F : FlowData a σ) {W : Returns.Weights} (h : Returns.Admissible W F.toDensity) :
    ∃ J : ℕ → Set PhasePoint, (∀ᶠ n in atTop, safe F n (J n) ∧ MeasurableSet (J n)) ∧
    High F.extended (fun n y => ∀ i, y i ∈ J n) := by
  let S := Initial.threshold_of F W h.mass
  obtain ⟨c,cp,b⟩ := Initial.ready_layers F S
  obtain ⟨J,j,k⟩ := Initial.regions F S h.returns cp b
  refine ⟨J,?_,k⟩
  filter_upwards [j] with n s
  exact ⟨fun z l => ⟨_,_,_,_,s.sub,s.good _ l⟩,s.meas⟩

end
end CoulombR12.Measured
