import CoulombR12.MixedPins.Tracks
import CoulombR12.Volume.Flexible

/-! Large physical edges satisfy the strong centre rule and neither type of prescribed removal. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MixedPins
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
open Measured (Ready Live saving)
open Successive (rank Exterior list low)
attribute [local irreducible] Density.move
variable {R P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}

variable (r₀ : Ready F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (pr : Proper q₀.order)
    {s₀ S : Finset (Ed q₀)} {Y₁ : Set (Ed q₀ → RoughPin)} {p₀ : Ed q₀ → RoughPin}
    {f : (Ed q₀ → RoughPin) → ℝ≥0∞} {c₁ : ℝ≥0∞}
    {wt : Ed q₀ → (Ed q₀ → RoughPin) → ℝ≥0∞}
    (home : q₀.order.z root = root) (away : Away α root)
    (vis : ∀ g ∈ Y₁, Live F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L S g z₁)
    (scope : Exterior (list q₀ U S) (low q₀ U S) m)
variable {B₁ : CoulombR12.Route.Frame H.verts a σ} {U₁ : B₁.Pulses C n}
    {g₁ g₂ : Ed q₀ → RoughPin}
open Measured (times points anchor Data)

variable (loc : Placed B₁ q₀ root)
    (a₁ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L
      (times g₁) (points g₁ z₁) P hn hc)
    (a₂ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L
      (times g₂) (points g₂ z₂) Q hn hc')

open Moments (Lane absoluteCost)
open PinMoment (threshold)
variable (delta : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n)
    (lane : Lane cal A w Λ d M i P)
    {j₂ : Sym2 H.verts}

def hard (B : VlasovBackground) (A : Graph.Settings) (e : LocalEdge P) :=
  P.N^(7/10:ℝ) < Dates.mass B A e

def room (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings) (N : ℝ) :=
  Moments.Spare w cal A N ∧ ∀ i ≤ w.g, threshold (Scales.params w i) N < absoluteCost cal

theorem enough (cal : Calibration B) (tiny : w.p.nu < A.ψ/10^8) :
    ∀ᶠ N : ℝ in atTop, room w cal A N := by
  apply (Moments.spare cal A tiny).and
  apply (Filter.eventually_all_finite (Set.finite_Iic w.g)).mpr
  intro l _
  filter_upwards [eventually_ge_atTop (0:ℝ),(tendsto_rpow_neg_atTop (half_pos (Scales.params w l).chi_pos)).eventually
    (gt_mem_nhds (Moments.cost_pos cal))] with N n₀ h
  rw [threshold,neg_div]
  exact (div_le_self (Real.rpow_nonneg (by positivity) _) (by norm_num : (1:ℝ) ≤ 4)).trans_lt h

include lane in
lemma intense (h : hard B A e) :
    1 ≤ primary e ∧ Dates.centred B A e := by
  have a := lane.data
  have iso := a.actual.large e
    ((Real.rpow_le_rpow_of_exponent_le a.jump.one (by have c := w.p.hlam_lt; norm_num at c; linarith)).trans h.le)
  obtain ⟨p,q,_⟩ := a.cert e iso
  have up : Dates.mass B A e ≤ Dates.cost cal A * Real.log P.N * p.Wscale := by
    rw [Profile.Wscale,q]
    exact Dates.mass_upper A a.setup.n₃ (a.cert e iso)
  have v := (Real.one_le_rpow a.jump.one (by norm_num : (0:ℝ) ≤ 4/15)).trans
    (Dates.strong_amp P.hN (a.setup.pos e) (a.floor e)
      (h.le.trans up) lane.changes.growth p.Wscale_pos)
  rw [←q,←p.Dscale_eq,p.peak_eq,q] at v
  refine ⟨v,iso,(Real.rpow_le_one_of_one_le_of_nonpos a.jump.one (by linarith [A.pp])).trans v,?_⟩
  exact ((Real.rpow_le_rpow_of_exponent_le a.jump.one (by norm_num :
    -(1/10:ℝ) ≤ 7/10)).trans h.le).trans (a.setup.physical a.test e)

include lane in
lemma cannot_choose (r : room w cal A P.N) (h : hard B A e) :
    ¬Insertion.chosen B A w e o := by
  cases o with
  | false =>
    intro x
    exact (r.1 0 _ (Or.inl x)).2.not_ge (Moments.hard_mass lane e h)
  | true =>
    intro x
    have t := Real.rpow_lt_one_of_one_lt_of_neg (by linarith [lane.data.setup.n₃] : 1 < P.N)
      (by linarith [A.pp] : -A.ψ/100 < 0)
    exact ((intense lane h).1.trans x.2).not_gt t

end
end CoulombR12.MixedPins
