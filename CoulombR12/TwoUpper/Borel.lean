import CoulombR12.TwoUpper.Region

/-! Joint Borel dependence on the true heavy pin, the initialization, free phases and all observed dates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoUpper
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
variable {n k : ℕ} {a σ H d μ M Q R δ t ℓ Y : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {U : Full n} {r : Route w U} {c : Pick r} {g : Mount r}
    {I : Type} [Fintype I] {B : SimpleGraph r.J.verts}
    {b : Deck B I (TwoFee.gate F w H)}
    {p : I → RoughPin} {φ : Fin 2 → ℝ} {z : TwoWeights.omitted r → ℝ}
    {L : r.J.verts → ℝ → PhasePoint} {v : TreeVolume.Times r.q}
    {Z : r.J.verts → PhasePoint} {τ : Sym2 r.J.verts → ℝ}
variable {h₁ : History F w A n μ₁}
    {b₁ : Deck (CoreGraph.outside (graph (Seat.zero r) c) (TwoIntegral.rest g.left g.right))
      (Others g.slot) (TwoFee.gate F w H)}
    {j : RoughPin} {p₁ : Others g.slot → RoughPin} {x₀ x₁ : PhasePoint} {m₀ : ℝ}
    {clock : (Core r.q r.J → RoughPin) → ℝ} {y₁ : Config (Core r.q r.J)}
set_option synthInstance.maxSize 900
open TwoObserved (Fixed rad scene planted fixedJoint)
open TwoIntegral (highIntegral)
open TwoWeights (localFactor amount event)
variable {D : ℝ} {K : Set ((RoughPin × PhasePoint) × Joint r.J.verts)} {T : Set (Pins.Times n)} {m : ℕ}
    {u : RoughPin × PhasePoint} {E : Set (Config (Core r.q r.J) × PhasePoint)}

variable {Ω : Type} [MeasurableSpace Ω] {U₀ : Ω → Base}
    {P : Ω → Others g.slot → RoughPin} {Z₀ : Ω → r.J.verts → PhasePoint}
    {time : Ω → Sym2 r.J.verts → ℝ}

def paths (F : FlowData a σ) (cal : Calibration F.base) (Y : ℝ) (g : Mount r) (u : Base) :=
  TwoIntegral.anchor F n (TwoObserved.cap F cal Y) (PinMoment.pin u.1.1) (g.fast u.1 u.2)

lemma continuous (u : Base) : Continuous (paths F cal Y g u) := TwoIntegral.continuous ..

attribute [local irreducible] followOnInterval Frame.fast
lemma motion {t s : Ω → ℝ} {x : Ω → Anchor.Pair} {N : ℕ}
    (b : Measurable t) (p : Measurable s) (v : Measurable x) :
    Measurable (fun z => TwoIntegral.anchor F N R (s z) (x z) (t z)) := by
  simpa only [Function.comp_def, TwoIntegral.anchor] using
    (TwoIntegral.follow_cont F.extended N R).measurable.comp ((p.prodMk v).prodMk b)

lemma moves (m : Measurable U₀) :
    Anchor.Frame.Moves (fun i => paths F cal Y g (U₀ i)) := by
  intro t b
  have p : Measurable (fun u : Base => PinMoment.pin u.1.1) :=
    measurable_fst.fst.max measurable_const
  unfold paths
  apply motion b
  · exact p.comp m
  exact g.toFrame.fast_m.comp m

lemma planted_m (a₀ : Measurable U₀) (p : Measurable P) :
    Measurable (fun i => planted F cal Y g (U₀ i).1 (U₀ i).2 (P i)) :=
  Measurable.of_eval fun x => g.toFrame.plant_m _ _ (moves (F:=F) (cal:=cal) (Y:=Y) (g:=g) a₀) (merge_m a₀.fst p) x

lemma family (m : Measurable U₀) (z : Measurable Z₀) :
    ShortRank.Model.Family (fun i => (scene F cal Y g (U₀ i).1 (U₀ i).2).lines (Z₀ i)) := by
  intro i
  have t := moves (F:=F) (g:=g) (cal:=cal) (Y:=Y) (m.comp (measurable_fst (β:=ℝ)))
    Prod.snd measurable_snd
  dsimp only [TwoObserved.scene,TwoIntegral.viewed,ShortRank.Scene.lines,TwoIntegral.frozen]
  by_cases h₀ : i = g.left
  · simp only [ite_eq_left h₀]
    exact t.fst
  by_cases h₁ : i = g.right
  · simp only [ite_eq_right h₀,ite_eq_left h₁]
    exact t.snd
  simp only [ite_eq_right h₀,ite_eq_right h₁]
  exact (ShortRank.Model.family (allFree F r.J.verts) i).comp
    ((z.comp measurable_fst).prodMk measurable_snd)

lemma test_m (k : MeasurableSet K) (m : Measurable U₀) (z : Measurable Z₀)
    (t : Measurable time) :
    Measurable (fun i => test b₁ cal Y K (U₀ i) (Z₀ i) (time i)) :=
  Measurable.ite ((m.prodMk (z.prodMk t)) k) (product_m (family m z) t) measurable_const

end
end CoulombR12.TwoUpper
