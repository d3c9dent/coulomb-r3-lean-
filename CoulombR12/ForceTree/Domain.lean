import CoulombR12.ForceTree.Pins

/-! Bound the phase region, the dummy root pin and every transported vertex of the full comparison. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ForceTree
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe
open Exceptional hiding high
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)
open Rays Primitive
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}
variable {k : Fin n} (delta : r₁.δ' ≤ r₁.p.deltaStar) (term : Graph.Terminal r₁ D₀ Z n)
    (inj : Injective σ)
variable {ε M₁ D₁ : ℝ} {Q : Finset (Sym2 V)} {z₀ : PhasePoint}
    {anchor : (V → RoughPin) → Icc (-a) T} {Z₀ : Set ((V → RoughPin) × PhasePoint)}
    {match₀ : Matching J}
variable {τ₀ d₂ R₁ H₀ : ℝ} {flag : Bool} {tag : Sym2 V → Bool}
    (lim : Limits F A r₁ u₀ Λ C M₁ M K L n)
    (field : b.B = Window.canonical F.toDensity)
variable (root : Root B (pulses b C n J match₀) σ p)
    (full₀ : History F S r₁ u₀ Λ c d D m M₁ M K L full b J σ p hn hc x)

lemma region_meas (F : FlowData a T) (C : ℝ) : MeasurableSet (region F C) :=
  measurableSet_closedBall

lemma region_finite (F : FlowData a T) (C : ℝ) :
    (volume : Measure PhasePoint) (region F C) < ⊤ :=
  measure_closedBall_lt_top

include lim field root full₀ in
theorem supported (dummy : p b.root = 0) (i : V) :
    Short.Support (pulses b C n J match₀) (region F C) (window F C) p i := by
  have g := result lim field full₀ root (ε:=error n) (.inl ⟨rfl,rfl⟩)
  refine ⟨?_,Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact g.dyn.start i)⟩
  rcases eq_or_ne i b.root with t|t
  · rw [t,dummy]
    exact ⟨b.reg.origin,by change ‖(0:R3)‖ ≤ _; rw [norm_zero]; exact (cap_size F lim.large).2.le⟩
  have a : 0 < b.G.dist b.root i := Nat.pos_of_ne_zero
    (fun h => t (b.tree.connected.dist_eq_zero_iff.mp h).symm)
  exact (valid_pin full₀ g (z:=treeParent b.G b.tree b.root i a) (o:=i)
    ⟨a,rfl⟩ (le_refl _)).1

include lim field root full₀ in
theorem dynamics (tested : ∀ v y, s(v,y) ∈ Q → Chord F u₀ hn hc b σ v y) :
    Short.Dynamics (pulses b C n J match₀) Q p (Primitive.cap F C) := by
  have g := result lim field full₀ root (ε:=error n) (.inl ⟨rfl,rfl⟩)
  refine ⟨g.dyn.bound,?_⟩
  intro i j e
  have z := tested i j e
  obtain ⟨_,_,h,r⟩ := full₀.stopped
  obtain ⟨s,k,v⟩ := of_values h (lim.facts h full₀.start full₀.delta r).contact
    (full₀.layout.inj.ne z.ne) z.present
  let a := b.change ((pulses b C n J match₀).forces p)
  have d (i : V) : dist (a.run p i s).1 (B.x (σ i) s) ≤ error n := by
    have m := g.dyn.dist i s k
    rw [Prod.dist_eq] at m
    have p : 0 ≤ error n := Real.rpow_nonneg (by positivity) _
    exact ((le_max_left ..).trans m).trans (by linarith)
  refine ⟨s,Icc_subset_Icc le_rfl h.first.mem.2 k,?_⟩
  rw [←dist_eq_norm]
  exact Comparison.close (d i) (d j) v lim.space.meet

end
end CoulombR12.ForceTree
