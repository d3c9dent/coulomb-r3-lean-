import CoulombR12.Selection.Cover

/-! Summing the measurable majorants for a fixed ticket. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Selection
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

variable {η v C Y : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open TreeVolume (Ed Times label Orientation Away bridges lost taxCount discounted)
open FirstEquality (Ticket Tickets rank retained omitted mem_label chords)
open Successive (Proper)
open Coordinates.Range (Mode)
attribute [local instance high] Replay.liveEq
variable {G₀ M₀ g : ℕ} {q₁ : Branch H} {t₀ : H.verts → ℝ} {ξ : H.verts}
    {J₂ J₃ : SimpleGraph H.verts} {α : Orientation q₀}
    {a₀ : Ticket w g H}


open Reduction
variable {B₁ : CoulombR12.Route.Frame H.verts a σ}
    {Q₁ : Finset (Sym2 H.verts)} {t₁ : Times q₀}
    {ask : GroupSystem n → Times q₀ → Prop}
    {L : Volume.Shell q₀}
open SimpleGraph (Walk Adj isBridge_iff isAcyclic_iff_forall_adj_isBridge deleteEdges_adj)
open MixedPins (Placed)
open ForceTree (Chord ShortPath)

open TreeVolume (project)
open MixedPins (graph)
open Returns (Weights Threshold)
open CoulombR12.Comparison (monitor)
open Volume (Realizes paired tagged)
variable {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ C₀ L₀ : ℝ} {m₁ : ℕ} {S : Finset (Ed a₀.q)} {J₁ : Set PhasePoint}
    {v₀ : Times a₀.q} {τ : State n → ℝ} {Ω : State n → Ed a₀.q → Measure ℝ}
    {R : Set (State n × Times a₀.q)} {f : State n × Times a₀.q → ℝ≥0∞}
    {L₁ : Volume.Shell a₀.q}

open Plain (Compatible Dense Options Hit Joint)
open FirstEquality (Known forget boundAt)
open Draws (kernel sectionMass)
open scoped CoulombR12.Volume
variable {X₀ : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀}
    {x₁ : X₀} {E : Set (State n × Pins.Times n)}


variable (opt : Options F S₀ w cal₀ A Λ d M ε D Z c₀ d₁ D₁ v C₀ C L₀ k b m₁ r n J₁) (pay : Survey F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k m₁ M₀ J₁ obs)

include opt pay in
theorem total (du : D ≤ 1) (t : Tickets w g n) :
    ∃ f : State n → ℝ≥0∞, Measurable f ∧
      (∫⁻y, f y ∂Volume.iid F.base (Fin n)) ≤ due F w A Z v C k b r M₀ t ∧
      ∀ᵐ y ∂Volume.iid F.base (Fin n), ∀ x : X₀, x.val=y → accepted obs ε k t.2 x →
        ENNReal.ofReal (amount obs d M k b g t.1 t.2.request x) ≤ f y := by
  obtain ⟨H,a₀⟩ := t
  by_cases e : ∃ x : X₀, accepted obs ε k a₀ x
  case neg =>
    refine ⟨fun _ => 0,measurable_const,by simp,Eventually.of_forall ?_⟩
    exact fun _ x _ h => (e ⟨x,h⟩).elim
  obtain ⟨x,h⟩ := e
  have small := limit a₀ h.1 opt.prep.ready.regular.data.dp du
  have p : 0 < (n:ℝ) := by linarith [opt.n₃]
  choose f m v₁ c using (fun l : Masks a₀ =>
    one opt pay a₀ l.1 l.2.1.val l.2.2.1.val (decode p a₀.q a₀.F l.2.2.2))
  refine ⟨fun y => ∑ l, f l y, Finset.measurable_sum _ (fun _ _ => m _),?_,?_⟩
  · rw [lintegral_finsetSum _ (fun _ _ => m _)]
    refine (Finset.sum_le_sum (fun l _ => v₁ l)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,due,ite_eq_left small]
    have q := count_le a₀ (by have := h.2.1.split; have := a₀.small; omega)
    exact mul_le_mul_left (Nat.cast_le.mpr q) _
  filter_upwards [ae_all_iff.mpr c] with y hy
  rintro z rfl e
  rcases (eligible obs d M k b a₀ z).eq_empty_or_nonempty with u|u
  · rw [as_mass]; simp [Chords.retainedMass,u]
  obtain ⟨l,t⟩ := cover opt pay p e u
  exact (hy l z rfl e t).trans (Finset.single_le_sum (f:=fun l => f l z.val)
    (fun _ _ => bot_le) (Finset.mem_univ l))

end
end CoulombR12.Selection
