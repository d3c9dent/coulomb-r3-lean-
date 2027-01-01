import CoulombR12.TreePrices.Size

/-! Including the root volume for one test or a packing of present cycles. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreePrices
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Reduction.Blocks Coordinates.Replay
open Passages Passages.Angles Returns
open Coordinates.Range (Branch)
open TreeVolume (Ed Orientation Away Config assign incoming Held outside)
open MixedPins (Placed)
open Volume (ordinaryLaw constant extent ceiling OrdinaryFees)
open Restriction (sectionCost)
open CoulombR3.Section4.Marginal (Free)
open Integrals (Parameters Sample Witnesses HasFan)
open scoped CoulombR12.Volume
attribute [local irreducible] Density.move Force.go
set_option maxRecDepth 4096

variable {n m r M₀ : ℕ} {a σ c d D M₁ C M K L v : ℝ} {F : FlowData a σ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {Y : ∀ n, Set (State n)}
    {H : Full n} {q₀ : Branch H} {α : Orientation q₀} {root x y : H.verts}
    {B₁ : Route.Frame H.verts a σ} {J₂ J₃ : SimpleGraph H.verts} {J₄ : H.coe.Subgraph}
    {Q Q₀ : Finset (Sym2 H.verts)} {D₀ : Finset (Ed q₀)}
    {anchor : (H.verts → RoughPin) → Icc (-a) σ}
    {E : Set (Config (Ed q₀))}
    (loc : Placed B₁ q₀ root) (tree : q₀.tree.IsTree) (away : Away α root)
    (home : root ∈ J₄.verts) (held : Held tree J₄)
    (area : ∀ j : Ed q₀, j ∈ D₀ ↔ j.val ∈ J₄.edgeSet)
    (field : B₁.B = Window.canonical F.toDensity) (ma : Measurable anchor) (me : MeasurableSet E)
    (lo : 0 ≤ v) (hi : v ≤ 1/18)
    (path : B₁.G.dist x y < 8 → s(x,y) ∈ Q₀)

variable (ok : Ready F S cal w A Λ c d D m C M₁ M K L n)
    (one : Witnesses F S w A Λ c d D m M₁ M K L n B₁ J₂ J₃ {s(x,y)} Q₀ anchor
      (Unmarked.event α root E))
    (ws : Witnesses F S w A Λ c d D m M₁ M K L n B₁ J₂ J₃ Q Q anchor
      (Unmarked.event α root E))
    (small : w.β ≤ Fan.β₀/4000)
    (fan : HasFan F S w A Λ c d D m M₁ M K L n M₀ B₁ J₂ J₃ Q anchor
      (Unmarked.event α root E))
    (hr : 0 < r) (size : packK (2*r) M₀ ≤ Q.card)

include loc tree away field ma me lo hi ok one path in
theorem single :
    ((Measure.pi (ordinaryLaw w F.base A v q₀)).prod volume) E ≤
      Integrals.price F C (ceiling w F.base A) n H.edgeSet.ncard 1 := by
  have ord : ∀ j, IsFiniteMeasure (ordinaryLaw w F.base A v q₀ j) :=
    ordinary_finite lo hi ok.fees
  rw [Unmarked.event_volume tree away _ me]
  rcases (Unmarked.event α root E).eq_empty_or_nonempty with e|e
  · rw [e,measure_empty]; exact bot_le
  have kp := positive one (Finset.singleton_nonempty _) e
  obtain ⟨μ,prob,fees⟩ := reference loc tree lo hi ok.fees ok.lim.length ok.size J₂
  have fin := vertex_finite (root:=root) (q₀:=q₀) tree lo hi ok.fees
  exact (Integrals.use_one ok.lim field fees (vertex_mass tree lo hi ok.fees) ok.budget ma
    (Unmarked.event_meas α root me) one path kp).trans (count loc F w A C 1)

include loc tree away field ma me lo hi ok ws small fan hr size in
theorem many :
    ((Measure.pi (ordinaryLaw w F.base A v q₀)).prod volume) E ≤
      Integrals.price F C (ceiling w F.base A) n H.edgeSet.ncard r := by
  have ord : ∀ j, IsFiniteMeasure (ordinaryLaw w F.base A v q₀ j) :=
    ordinary_finite lo hi ok.fees
  rw [Unmarked.event_volume tree away _ me]
  rcases (Unmarked.event α root E).eq_empty_or_nonempty with e|e
  · rw [e,measure_empty]; exact bot_le
  have kp := positive ws (pack_pos size) e
  obtain ⟨μ,prob,fees⟩ := reference loc tree lo hi ok.fees ok.lim.length ok.size J₂
  have fin := vertex_finite (root:=root) (q₀:=q₀) tree lo hi ok.fees
  exact (Integrals.use_many ok.lim field fees (vertex_mass tree lo hi ok.fees) ok.budget ma
    (Unmarked.event_meas α root me) ws kp small fan hr size).trans (count loc F w A C r)

end
end CoulombR12.TreePrices
