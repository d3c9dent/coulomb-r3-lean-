import CoulombR12.MixedPins.Arrays
import CoulombR12.MixedPins.Congruent

/-! Neither a mark nor a weak pin with increased weight is a retained impulse. -/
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

variable (reg : ExteriorBounds.Regime w cal₀ A)
    (lay : ForceTree.Layout Primitive.full P A B₁ U₁.H Subtype.val)
    (ch : ∀ j ∈ S, ¬tagged U q₀ j → Graph.enlarged F.base A (edge H hn hc j.val) P.t₁)

include reg a₁ in
lemma mark_low (j : Ed q₀) (t : tagged U q₀ j) :
    ¬Primitive.high Primitive.full P σ A (α.child j) (α.father j) := by
  obtain ⟨_,_,_,s,_⟩ := a₁.real.pay
  have u := s.data
  let e := edge H hn hc j.val
  have step : bulkWeight P σ A.A (α.child j) (α.father j) =
      Marks.weight e σ A.Tbar A.A := by
    dsimp only [e]
    rw [α.names]
    exact Graph.reads u.setup u.stop A hn hc _ _ (α.ne j)
  have m : e.initialScale * Marks.weight e σ A.Tbar A.A ≤ P.N^(100*A.ψ) :=
    (u.test.marked_bound ((a₁.real.tags hn hc j).mp t)).1
  have c := Real.rpow_lt_rpow_of_exponent_lt (by linarith [u.setup.n₃] : 1 < P.N)
    (show 100*A.ψ < -(1/3:ℝ)+7/10 by linarith [reg.narrow])
  rw [Real.rpow_add P.hN] at c
  intro h
  rw [Primitive.high,step] at h
  exact c.not_ge ((mul_le_mul (u.floor e) h.le (Real.rpow_nonneg P.hN.le _) (u.setup.pos e).le).trans m)

include reg a₁ loc away lay ch in
lemma unlocked (j : Ed q₀) (h : j ∈ S) : B₁.ordinary U₁.H (α.child j) := by
  by_cases t : tagged U q₀ j
  · obtain ⟨m,p⟩ := loc.branch away j
    intro d f
    rw [p] at f
    exact mark_low a₁ reg j t (lay.kept f.symm)
  obtain ⟨_,_,_,s,_⟩ := a₁.real.pay
  have d := ch j h t
  rw [α.names] at d
  exact Inflate.ordinary (hn:=hn) (hc:=hc) (pred:=fun _ => α.father j) s.data.setup s.data.stop
    ((Volume.top_pos w).le.trans reg.room) lay rfl (loc.branch away j) d

include reg a₁ a₂ loc away lay ch pr in
lemma unchanged (sub : s₀ ⊆ S)
    (v : agrees (tagged U q₀) s₀ p₀ g₁) (u : agrees (tagged U q₀) s₀ p₀ g₂) :
    U₁.forces (array α i t₀ U Y₀ g₁) = U₁.forces (array α i t₀ U Y₀ g₂) := by
  apply forces_congr
  intro x ne
  obtain ⟨j,m,rfl⟩ := changes pr a₁ a₂ v u x ne
  exact unlocked away loc a₁ reg lay ch j (sub m)

end
end CoulombR12.MixedPins
