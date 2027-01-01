import CoulombR12.MarkPins.Arrive
import CoulombR12.MarkPins.Sharp
import CoulombR12.Successive.Use

/-! Read the mark in the direction of the integral and bound the impact at a high peak. -/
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

theorem ordered (ne : i₀ ≠ j₀) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (tag : Marks.marked B A.ψ (labels hn hc s(i₀,j₀)))
    (l : q₁ ≤ (labels hn hc s(i₀,j₀)).initialScale) :
    Marks.mark B P.N A.ψ (history P 0 i₀) (history P 0 j₀) ∧
    q₁ ≤ Marks.speed P.N (history P 0 i₀) (history P 0 j₀) := by
  let e := labels hn hc s(i₀,j₀)
  have a : s(e.left,e.right) = s(i₀,j₀) := labels_spec hn hc _ (by simpa using ne)
  change Marks.mark B P.N A.ψ (history P 0 e.left) (history P 0 e.right) at tag
  change q₁ ≤ Marks.speed P.N (history P 0 e.left) (history P 0 e.right) at l
  rcases Sym2.eq_iff.mp a with u|u
  · rw [u.1,u.2] at tag l
    exact ⟨tag,l⟩
  rw [u.1,u.2] at tag l
  exact ⟨(Initial.flip_mark ..).mp tag,l.trans_eq (Initial.flip_speed ..)⟩

lemma by_height {f : Profile P e.left e.right}
    (q : f.Q = e.initialScale) (a : 1 ≤ primary e)
    (pos : 0 < q₁) (l : q₁ ≤ e.initialScale) :
    f.p ≤ radius P.N q₁ := by
  have g : 1 ≤ f.Dscale := by rw [f.peak_eq,q]; exact a
  apply f.relations.1.trans_le
  refine (div_le_self (Marks.radius_pos P.hN f.hQ).le (Real.one_le_sqrt.mpr g)).trans ?_
  rw [q]
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr pos) (Real.sqrt_le_sqrt l)

end
end CoulombR12.Measured
