import CoulombR12.Volume.Tags

/-! Both orientations give the same pulse weight and speed control at every admissible anchor. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Volume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open Coordinates.Range (Scene Order Branch Mode)
variable {n k b i j : ℕ} {α σ D Z d M K₀ ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {δ : Bool}
    {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData α σ} {t₀ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {cal₀ : Calibration F.base} {q : Branch H} {m : Mode H}
    {x y z : H.verts} {η s C : ℝ}
open TreeVolume (Ed Times label project putTimes put_eq put_out put_back on_paths changeSet
  change_off change_tracks buffer scene)
variable {v : Times q}
open Restoration (ReadSame read_eq observed Close castPin)
open TreeVolume (Orientation Rows Extra Fixed Cell split cells neighbouring truth preserves
  measurements firm cell)
variable {o : Orientation q} {r : Rows q x}
    {z₀ z₁ : Phases H.verts} {a₀ : State n} {l : Extra q x → Cell}
open TreeVolume (Raw Fits Related align clocks adjust lost decode cast_zero datum decode_preserves rows)
variable {use : Set (Ed q)}
open TreeVolume (Config pack pack_measurable chargePins charged integrate density_pi measurable_tensor)
variable {u : Times q → H.verts → ℝ}
    {R : Set (State n × Times q)} {f : State n × Times q → ℝ≥0∞}
    {g : Config (Ed q) → ℝ≥0∞} {ρ : Ed q → RoughPin → ℝ≥0∞} {K : ℝ≥0∞}
    {τ : State n → ℝ} {μ₀ : Ed q → Measure ℝ}
variable {Ω : State n → Ed q → Measure ℝ} {p : Ed q → State n × ℝ → ℝ≥0∞}
open TreeVolume (Ranges spanR infR boundsR embed_pair pre rate pre_cast rate_sub
  mark_of_ranges free bridge surcharge charge expense charges cell_near)
open Restoration (deleted_bill)
open Coordinates.Range (Given)
open CoulombR3.Section4.Marginal (trial)
variable (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P)
    {z₂ : Phases (Ed q) × PhasePoint}

open TreeVolume (phaseDiff scale)

lemma pulse_flip (P : GroupSystem n) (i j : Fin n) (T a C : ℝ) :
    P.pulseWeightMeasure i j T a C = P.pulseWeightMeasure j i T a C := by
  have z : P.pulseWeightDensity i j T = P.pulseWeightDensity j i T := by
    funext t
    rw [GroupSystem.pulseWeightDensity,GroupSystem.pulseWeightDensity,P.r_symm i j,P.qScale_symm i j]
  rw [GroupSystem.pulseWeightMeasure,GroupSystem.pulseWeightMeasure,
    GroupSystem.pulseInitialWindow,GroupSystem.pulseInitialWindow,P.r_symm i j,P.qScale_symm i j,z]

theorem physical_edge (B : VlasovBackground) (A : Graph.Settings) (o : Orientation q) (j : Ed q)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    Dates.physical B A (edge H hn hc j.val) =
      P.pulseWeightMeasure (o.child j) (o.father j) B.T A.Tbar A.A := by
  rw [o.names]
  let i₀ := (o.child j).val
  let j₀ := (o.father j).val
  change (labels hn hc s(i₀,j₀)).omega _ _ _ = _
  rw [LocalEdge.omega]
  rcases Sym2.eq_iff.mp (labels_spec hn hc s(i₀,j₀) (by simpa using o.ne j)) with f|f
  · rw [f.1,f.2]
  rw [f.1,f.2,pulse_flip]

lemma scale_edge (o : Orientation q) (j : Ed q)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (ht : s ∈ Icc 0 P.t₁)
    (a : cal.Applies (edge H hn hc j.val)) :
    scale P.N (phaseDiff P (o.child j) (o.father j) s) ≤ cal.Cq*(edge H hn hc j.val).initialScale := by
  rw [o.names] at a ⊢
  let i₀ := (o.child j).val
  let j₀ := (o.father j).val
  let e := labels hn hc s(i₀,j₀)
  obtain ⟨F,p,_,_,d,_⟩ := a
  have l : P.qScale e.left e.right s ≤ cal.Cq*e.initialScale := by
    rw [←d,show e.initialScale = F.Q from p.symm]
    exact (F.hq s ht).2
  change P.qScale i₀ j₀ s ≤ cal.Cq*e.initialScale
  have f : s(e.left,e.right) = s(i₀,j₀) := labels_spec hn hc s(i₀,j₀) (by simpa using o.ne j)
  rcases Sym2.eq_iff.mp f with g|g
  · rw [g.1,g.2] at l; exact l
  rw [g.1,g.2,P.qScale_symm j₀ i₀] at l
  exact l

end
end CoulombR12.Volume
