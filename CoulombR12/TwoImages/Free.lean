import CoulombR12.TwoObserved.High

/-! Borel image of the full free change of variables, even for a merely measurable root-time convention. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoImages
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration
open Spread Anchor
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
open TwoChords.CoreGraph
open TwoSheet
open TwoIntegral (Integrand rest mem_rest viewed allFree)
open Specification (Route Seat Core twig)
open VelocityTest (name code)
open TwoWeights (eligible Pick select Source)
open TwoLayout (cycle positions aside graph tips chosen)
open TwoIntegral (History)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
open TwoChords.Residence (base)
open Spread (PairBin)
set_option synthInstance.maxSize 900
variable {n k : ℕ} {a σ H D d μ M Q R δ t ℓ Y : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {B : SimpleGraph V}
    {s : Slots B (I ⊕ Fin 2)} {y : PhasePoint}
    {U : Full n} {r : Route w U} {g : Mount r}
variable {φ ψ : Fin 2 → ℝ} {u v : I → ℝ} {x y₀ : Config I}
    {p₀ : Seat r} {c : Pick r}
    {j : RoughPin} {p₁ p₂ : Others g.slot → RoughPin} {x₀ x₁ : PhasePoint} {m₀ : ℝ}

abbrev Dates := Fin 2 → ℝ
abbrev Retained (I : Type) := Config I × Dates

lemma times (s : Slots B (I ⊕ Fin 2)) (e : s.allTimes u φ = s.allTimes v ψ) :
    u = v ∧ φ = ψ := by
  constructor
  · funext i
    rw [←s.at_tree u φ i,e,s.at_tree]
  funext i
  rw [←s.at_chord u φ i,e,s.at_chord]

variable {D₀ : SimpleGraph V} (b : Layout D₀ I)
def take (F : FlowData a σ) (s : Slots B (I ⊕ Fin 2)) (z : Retained I) : Joint V :=
  (TwoLayout.start F b z.1,s.allTimes (clocks z.1.1) z.2)

lemma take_m : Measurable (take b F s) :=
  (b.initial_m.comp measurable_fst).prodMk (s.allTimes_m.comp
    ((Paper.clocks_m.comp measurable_fst.fst).prodMk measurable_snd))

lemma unpack (t : I → ℝ) (z : (I → PhasePoint) × PhasePoint)
    (k : Paper.inSpan (Monitor.clock F) t) :
    b.readout (Monitor.clock F) F.field t (TwoLayout.start F b (TreeVolume.pack t z)) = z := by
  apply Prod.ext
  · exact funext fun i => b.at_pin i (k i) z
  change update _ b.root _ b.root = _
  rw [update_self]
  exact b.at_root t z

lemma initial_inj (kx : Paper.inSpan (Monitor.clock F) (clocks x.1))
    (t : clocks x.1 = clocks y₀.1)
    (e : TwoLayout.start F b x = TwoLayout.start F b y₀) : x = y₀ := by
  have a := unpack b (clocks x.1) ((fun i => (x.1 i).2),x.2) kx
  have d := unpack b (clocks y₀.1) ((fun i => (y₀.1 i).2),y₀.2) (t ▸ kx)
  change b.readout _ _ (clocks x.1) (TwoLayout.start F b x) = _ at a
  change b.readout _ _ (clocks y₀.1) (TwoLayout.start F b y₀) = _ at d
  rw [e,t,d] at a
  apply Prod.ext
  · exact funext fun i => Prod.ext (congrFun t i) (congrFun (congrArg Prod.fst a.symm) i)
  have e₂ := congrArg Prod.snd a.symm
  exact e₂

lemma image {K : Set (Retained I)} (u : MeasurableSet K)
    (h : ∀ z ∈ K, Paper.inSpan (Monitor.clock F) (clocks z.1.1)) :
    MeasurableSet (take b F s '' K) := by
  apply u.image_of_measurable_injOn (take_m b)
  intro x h₁ y _ e
  have g := times s (show s.allTimes (clocks x.1.1) x.2 = s.allTimes (clocks y.1.1) y.2
    from congrArg Prod.snd e)
  exact Prod.ext (initial_inj b (h _ h₁) g.1 (congrArg Prod.fst e)) g.2

end
end CoulombR12.TwoImages
