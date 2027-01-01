import CoulombR12.Measured.Data

/-! On-shell lower and upper bounds, and reconstruction at an arbitrary accurate phase measurement. -/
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

variable (r₀ : Frame F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (a₁ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₁ y₁ P hn hc)
    (a₂ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₂ y₂ Q hn hc')
    (tag : tagged U q₀ j₁)

namespace Data
include a₁ tag

lemma bounds :
    (n:ℝ)^(-(1/3:ℝ)) ≤ 2*L.speed j₁ ∧ L.speed j₁ ≤ 1 := by
  obtain ⟨_,_,_,h,_⟩ := a₁.real.pay
  have x := h.data.floor (edge H hn hc j₁.val)
  rw [h.physical.size] at x
  exact ⟨x.trans (a₁.shell j₁ tag).1.2,(a₁.shell j₁ tag).1.1.trans (min_le_left ..)⟩

include r₀ in
lemma scale : Budget w A n v (L.speed j₁) :=
  ⟨r₀.lo,r₀.limit.n₁,L.pos _,(bounds a₁ tag).2⟩

include r₀ in
lemma height (out : ¬paired q₀ j₁) :
    1 ≤ primary (edge H hn hc j₁.val) ∧ 1 ≤ 2*L.height j₁ := by
  have s := (a₁.real.separate r₀.slots hn hc j₁ tag out).1
  have e : 1 ≤ P.N := by rw [a₁.real.physical_copy.size]; exact r₀.limit.n₁
  have v := (Real.one_le_rpow e (by positivity [Scales.pos w i] : 0 ≤ 4*Scales.levels w i)).trans
    s.height.le
  exact ⟨v,v.trans ((a₁.shell j₁ tag).2 out).2⟩

include r₀ in
lemma echo (u : s ∈ Icc 0 P.t₁)
    (comp : Comparison w F.base A P Q (α.father j₁) 8 (2*C₀) v (L.speed j₁))
    (pin : ‖y₁.1 j₁ - point (H:=H) P (α.child j₁) (α.father j₁) s‖ ≤ 2*boxScaleP0 n v) :
    Echo F J₁ n A.ψ (L.speed j₁) (tolerance w F cal₀ A M C₀ n v (L.speed j₁))
      s (history Q 0 (α.father j₁)) (y₁.1 j₁) := by
  obtain ⟨_,_,_,h,_⟩ := a₁.real.pay
  have e := (a₁.real.tags hn hc j₁).mp tag
  have l := (a₁.shell j₁ tag).1.1
  rw [α.names j₁] at e l
  exact from_pin r₀.regular r₀.limit h (scale r₀ a₁ tag) e l (α.ne j₁) comp u a₁.initial pin

end Data

end
end CoulombR12.Measured
