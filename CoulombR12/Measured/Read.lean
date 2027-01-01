import CoulombR12.Measured.Basic

/-! Measurements at separate marks, including the bridge representatives and the negative window. -/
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
variable (out : ¬paired q₀ j₁)
include a₁ tag out

lemma time :
    v₁ j₁ ∈ Icc (-A.Tbar) σ ∧ pin (v₁ j₁) ∈ Icc 0 P.t₁ := by
  have g := (a₁.band j₁ tag out).2
  exact ⟨⟨(neg_le_neg (min_le_left ..)).trans g.1,g.2.trans a₁.real.ends⟩,
    ⟨le_max_right ..,max_le g.2 a₁.real.physical_copy.nn⟩⟩

omit tag in
lemma error :
    ‖y₁.1 j₁ - truth α v₁ P j₁‖ ≤ 2*boxScaleP0 n v := by
  have p : 0 < boxScaleP0 n v := boxScaleP0_pos (by linarith [a₁.real.size])
  by_cases a : j₁.val ∈ q₀.order.forest.edgeSet
  · rw [a₁.rel.kept j₁ a,datum,ite_eq_right (fun h => out h.1),sub_self,norm_zero]
    positivity
  exact cell_near p (a₁.rel.free j₁ a)

omit tag in
lemma positive (l : 0 ≤ v₁ j₁) :
    ‖y₁.1 j₁ - point (H:=H) P (α.child j₁) (α.father j₁) (v₁ j₁)‖ ≤ 2*boxScaleP0 n v := by
  have g := error a₁ out
  rw [truth,Restoration.segment,cast_zero _ l,show pin (v₁ j₁) = v₁ j₁ from max_eq_left l] at g
  exact g

include r₀ in
lemma velocity :
    ‖(y₁.1 j₁).2‖ ≤ size w cal₀ * L.speed j₁ := by
  have m := a₁.real.marked_bound r₀.bounds α a₁.shell j₁ tag (time a₁ tag out).2
  have b : ‖(truth α v₁ P j₁).2‖ ≤ Volume.radius w cal₀ (L.speed j₁) := m.2
  have h := error a₁ out
  rw [Prod.norm_def] at h
  have e : ‖(y₁.1 j₁).2 - (truth α v₁ P j₁).2‖ ≤ 2*boxScaleP0 n v :=
    (le_max_right ..).trans h
  have g := (Volume.radius_small r₀.limit.n₁ ((Volume.top_pos w).le.trans r₀.lo) r₀.hi).2
  rw [size_eq]
  apply (norm_le_norm_sub_add _ (truth α v₁ P j₁).2).trans
  linarith only [e,b,g,(bounds a₁ tag).1]

include r₀ in
lemma impact :
    -(M*radius n (L.speed j₁) / L.speed j₁) ≤ v₁ j₁ ∧
    ‖(point (H:=H) P (α.child j₁) (α.father j₁) (pin (v₁ j₁))).1‖ ≤
      cal₀.C*(1+M) * radius n (L.speed j₁) := by
  obtain ⟨_,_,_,h,_⟩ := a₁.real.pay
  have a := h.data.cert _ (h.data.marks _ ((a₁.real.tags hn hc j₁).mp tag))
  have m := a₁.band j₁ tag out
  have b := in_band a (height r₀ a₁ tag out).1 (L.pos _) (a₁.shell j₁ tag).1.1
    (zero_le_one.trans r₀.M₁) m.1 m.2.2
  rw [h.physical.size,α.names j₁] at b
  exact ⟨b.1,(read_distance (α.ne j₁) hn hc _).trans_le b.2⟩

end Data

end
end CoulombR12.Measured
