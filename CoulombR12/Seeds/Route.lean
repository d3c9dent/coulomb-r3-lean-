import CoulombR12.Seeds.One

/-! One simultaneous measurable offer for each discrete route, including empty fibres. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Seeds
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
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {o : Bool}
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



open Reduction
variable {B₁ : CoulombR12.Route.Frame H.verts a σ}
    {Q₁ : Finset (Sym2 H.verts)} {t₁ : Times q₀}
    {ask : GroupSystem n → Times q₀ → Prop}
    {L : Volume.Shell q₀}
open SimpleGraph (Walk Adj isBridge_iff isAcyclic_iff_forall_adj_isBridge deleteEdges_adj)
open MixedPins (Placed)
open ForceTree (Chord ShortPath)


open TreeVolume (project Held)
open Specification (Lengths Routes)
open Volume (tagged paired)
open FirstEquality (coefficient)
open Coordinates.Range (LocalLock)
open Returns (Weights Threshold)
open CoulombR12.Comparison (monitor)
open Chords (inside outside)
variable {D₀ I₀ : Full n} {J₄ : H.coe.Subgraph} {ξ₀ : J₄.verts} {cut : Option (Sym2 J₄.verts)}
    {a₀ : Specification.Route w H}
    {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ C₀ L₀ θ : ℝ} {m₁ : ℕ} {J₁ : Set PhasePoint}
    {R : Set (State n × Times a₀.q)} {f : State n × Times a₀.q → ℝ≥0∞}
    {L₁ : Volume.Shell a₀.q} {X₀ : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀}
    {x₁ : X₀} {E : Set (State n × Pins.Times n)}
open scoped CoulombR12.Volume

open TreeVolume (Config pack Cell observedTimes)
open FirstEquality (picture code picture_meas code_meas)
open Restriction (localCost)
open MixedPins (equal)
variable {s : ℝ} {D₂ : Finset (Ed q₀)}
    {ν : Ed q₀ → Measure RoughPin}
    {p₀ p₁ : Ed q₀ → RoughPin} {z : PhasePoint}
    {X₁ X₂ : Config (Ed q₀)} {h₀ h₁ : Config (Ed q₀) → ℝ≥0∞}
open MixedPins (totalPrice weakPrice)
open FirstEquality (fixed_edge)
open Specification (Seat)
variable {p₂ : Seat a₀} {h : Config (Ed a₀.q) → ℝ≥0∞}
    {t₁ : Times a₀.q} {U₁ : Set (Ed a₀.q)} {x₂ : State n}
    {p₂' : Ed a₀.q → RoughPin} {z₁ : PhasePoint}
open TreeVolume (scene Related)
open Volume (Realizes)
open Specification (omittedIntegral probabilities stitch)
open Selection (Codes decode)
open Counting (feasible)
variable {T₀ : Set (Pins.Times n)} {B₀ : ℝ≥0∞}
    {S : Finset (Ed a₀.q)} {l : Codes a₀.q a₀.F} {p : 0 < (n:ℝ)}
variable {u : Test a₀} {h₂ : Config (Ed a₀.q) → ℝ≥0∞}
    {x₂' : State n} {μ₁ : Sym2 (Fin n) → Measure ℝ}
open FirstEquality (Known forget)
open MixedPins (graph)
open Selection (Subtree edges_inj levels count Scale get shell)
open Restriction (Prepared Plan Majorant)
variable (prep : Prepared F w cal₀ A Λ d M ε D Z v C₀ C L₀ k b n J₁)
    (pay : Selection.Survey F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ G₀ m₁ M₀ J₁ obs)
    {acc : Accepted F w cal₀ A Λ β d M ε D Z k b a₀ u hn hc t₁}
variable {v₁ : Times a₀.q}
    (hit : event obs cal₀ d M ε k b a₀ u S J₂ J₃ L₁ P v₁)
    (opt : Plain.Options F S₀ w cal₀ A Λ d M ε D Z c₀ d₁ D₁ v C₀ C L₀ k b m₁ r n J₁)
    (loc : Placed B₁ a₀.q a₀.origin)
open Stamped (taxes)
open Unmarked (back)
open TreeVolume (internal_iff)
open Measured (times)
variable (room : Room w A) (a₁ : Accepted F w cal₀ A Λ β d M ε D Z k b a₀ u hn hc t₁)
    (off : ∀ j ∉ internal a₀, ¬tagged a₀.F a₀.q j)
    (m₀ : s(x,y) ∈ chords a₀.q) (no : s(x,y) ∉ a₀.J.edgeSet)
open FirstEquality (power power_le power_times power_zero power_plus power_one)
open Ranks (total top)
open Stamped (ordinaryCost stampedCost)
open Volume (laws ceiling payment)
open CoulombR12.Tree (d₀)
open Initial (ud)
open Restriction (factor)
variable {J₀ : ℕ} {c₂ : ℝ≥0∞}
variable (valid : u.Valid obs cal₀ d M ε k b)
    (sub : R ⊆ forget a₀.q '' part obs a₀ S J₂ J₃ L₁ u)
    (rec₁ : recorded (internal a₀) (boxScaleP0 n v) (u.upper L₁) h₂)
    (mr : MeasurableSet R) (mh : Measurable h₂)
    (small : (graphOf a₀).edgeSet.ncard ≤ J₀)
variable (cost : u.Costs (F:=F) cal₀ A θ v c₂)
    {sizes : Full n → ℕ}

def offer (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (ε Z v C θ : ℝ) (k b J₀ : ℕ) (K : ℝ≥0∞) (t : Routes w n) :=
  if Fintype.card t.1.verts ≤ 101*blockCount n then
    (Selection.count w t.2.q:ℝ≥0∞) * (price ε t.2 * (K * invoice F w A Z v C θ k b J₀ t.2))
  else 0

def Test.Pays (u : Test a₀)
    (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (M ε v : ℝ) (k J₀ : ℕ) (y : State n) (c : ℝ≥0∞) :=
  ∀ x : X₀, x.val = y → (graphOf a₀).edgeSet.ncard ≤ J₀ →
    Fintype.card H.verts ≤ 101*blockCount n → u.claim obs M ε v k x c

include pay opt in
lemma inactive (no : ¬∃ s, (x₁.val,s) ∈ u.event) (c : ℝ≥0∞) : u.claim obs M ε v k x₁ c := by
  rintro J T B₀ a mt i ⟨W,l,g⟩
  have zero : W = 0 := by
    funext t
    by_contra h
    obtain ⟨s,m,_⟩ := complete (g t h).1
    exact no ⟨s,m⟩
  rw [zero,lintegral_zero_fun] at l
  refine (integrate (pay.post x₁).1.toSchedule a opt.prep.ready.regular.reg.inheritZ mt i).trans ?_
  rw [le_antisymm l bot_le,mul_zero]; exact bot_le

variable (fund : Integrated u obs M θ v C k b J₀ c₂)

include pay opt valid fund in
theorem route_with :
    ∃ f : State n → ℝ≥0∞, Measurable f ∧
      (∫⁻ y, f y ∂Volume.iid F.base (Fin n)) ≤ offer F w A ε Z v C θ k b J₀ c₂ ⟨H,a₀⟩ ∧
      ∀ᵐ y ∂Volume.iid F.base (Fin n), u.Pays obs M ε v k J₀ y (f y) := by
  by_cases h : (graphOf a₀).edgeSet.ncard ≤ J₀ ∧ Fintype.card H.verts ≤ 101*blockCount n
  case neg =>
    refine ⟨fun _ => 0,measurable_const,by simp,Eventually.of_forall ?_⟩
    exact fun _ _ _ t s => (h ⟨t,s⟩).elim
  have p : 0 < (n:ℝ) := by linarith [opt.n₃]
  choose f m v₁ c using fun l : Masks a₀ =>
    one_with pay opt valid h.1 fund p l.2.2.2 l.1 l.2.1.val l.2.2.1.val
  refine ⟨fun y => ∑ l, f l y, Finset.measurable_sum _ (fun _ _ => m _),?_,?_⟩
  · rw [lintegral_finsetSum _ (fun _ _ => m _)]
    refine (Finset.sum_le_sum (fun l _ => v₁ l)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,offer,ite_eq_left h.2]
    exact mul_le_mul_left (Nat.cast_le.mpr (count_le a₀)) _
  filter_upwards [ae_all_iff.mpr c] with y hy
  rintro x rfl _ _
  by_cases g : ∃ s, (x.val,s) ∈ u.event
  case neg => exact inactive pay opt g _
  obtain ⟨s,b⟩ := g
  obtain ⟨x',e,q⟩ := valid _ _ b
  obtain rfl := Subtype.ext e
  obtain ⟨l,t⟩ := cover opt.prep p q
  intro J T B₀ a mt e tr
  exact (hy l x' rfl t J T B₀ a mt e tr).trans (Finset.single_le_sum (f:=fun l => f l x'.val)
    (fun _ _ => bot_le) (Finset.mem_univ l))

include pay opt room valid cost in
theorem route (J₀ : ℕ) :
    ∃ f : State n → ℝ≥0∞, Measurable f ∧
      (∫⁻ y, f y ∂Volume.iid F.base (Fin n)) ≤ offer F w A ε Z v C θ k b J₀ c₂ ⟨H,a₀⟩ ∧
      ∀ᵐ y ∂Volume.iid F.base (Fin n), u.Pays obs M ε v k J₀ y (f y) :=
  route_with pay opt valid (integrated pay opt room valid cost)

end
end CoulombR12.Seeds
