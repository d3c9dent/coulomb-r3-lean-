import CoulombR12.FullMark.Scales

/-! Cancel the graph inverse and normalization at a paired measurement. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FullMark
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
open Measured (Frame Data Ready tolerance multiplier flight anchor)
open MarkPins (enlarged)
open Returns (Weights Threshold Buffered returnCondition)
open FirstEquality (power power_plus power_le)

open Measured (loss Tight)
variable {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)} {c₀ : ℝ}

def exponent (A : Graph.Settings) (v η : ℝ) := -1+4*loss A v + 2*η

def inverse (B : VlasovBackground) (A : Graph.Settings) (N Q : ℝ) :=
  ENNReal.ofReal (2*Q/N^(Graph.inflation B A.ψ))

lemma positive (B : VlasovBackground) (A : Graph.Settings) (np : 0 < N) (qp : 0 < q₁) :
    0 < inverse B A N q₁ := ENNReal.ofReal_pos.mpr (by positivity)

lemma finite (B : VlasovBackground) (A : Graph.Settings) (N Q : ℝ) :
    inverse B A N Q ≠ ⊤ := ENNReal.ofReal_ne_top

def PairCost (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (M C₀ v η N : ℝ) :=
  ∀ Q : ℝ, 0 < Q → inverse F.base A N Q *
    (ENNReal.ofReal (N * Volume.flat F.base A N Q) *
      ENNReal.ofReal (N^η * Q^2 * tol w F cal A M C₀ N v Q ^ 4)) ≤
        ENNReal.ofReal (N^exponent A v η)

theorem pair_cost (w : Coordinates.Range) (F : FlowData a σ) (cal : Calibration F.base)
    (A : Graph.Settings) (M C₀ v : ℝ) (he : 0 < η) :
    ∀ᶠ N : ℝ in atTop, PairCost F w cal A M C₀ v η N := by
  have x : -1+4*loss A v+η < exponent A v η := by unfold exponent; linarith
  filter_upwards [PinMoment.log_budget x (show 0 ≤ 2*amplifier w F cal M C₀ ^ 4 by positivity) 0,
    eventually_gt_atTop (0:ℝ)] with N h np Q qp
  rw [inverse,Volume.flat,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq ?_) h
  rw [show tol w F cal A M C₀ N v Q ^ 4 = (tol w F cal A M C₀ N v Q ^ 2)^2 by ring,
    square cal M C₀ np qp,pow_zero,mul_one,Real.rpow_add np (-1+4*loss A v),
    show -1+4*loss A v = 1+(-1+2*loss A v)*↑(2:ℕ) by push_cast; ring,
    Real.rpow_add np 1,Real.rpow_one,Real.rpow_mul_natCast np.le]
  field_simp

end
end CoulombR12.FullMark
