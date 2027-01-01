import CoulombR12.RepeatCost.Capture

/-! Both endpoints are chosen before extending the seed. Their number is bounded by four to the power of the vertex count. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatCost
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
    {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {q₀ : Branch H}

variable {η v C : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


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
variable {D₀ I₀ : Full n} {J₄ : H.coe.Subgraph} {ξ₀ : J₄.verts}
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
variable {p₂ : Seat a₀} 
    {t₁ : Times a₀.q} {U₁ : Set (Ed a₀.q)} {x₂ : State n}
    {p₂' : Ed a₀.q → RoughPin} {z₁ : PhasePoint}
open TreeVolume (scene Related)
open Volume (Realizes)
open Specification (omittedIntegral probabilities stitch)
open Selection (Codes decode)
open Counting (feasible)
variable {T₀ : Set (Pins.Times n)} {B₀ : ℝ≥0∞}
    {S : Finset (Ed a₀.q)} {l : Codes a₀.q a₀.F} {p : 0 < (n:ℝ)}
open Seeds (Test Accepted Compatible internal read Inner observe graphOf)
open FirstEquality (Known project_meas)
open Measured (times points Data Ready)
variable {J₀ : ℕ} {root : H.verts}
  {T₁ : Set (X₀ × Pins.Times n)} {U : Volume.Shell a₀.q → Config (Ed a₀.q) → ℝ≥0∞}
  {Y W₂ K₂ : ℝ≥0∞} {R₂ : (Ed a₀.q → RoughPin) → Set PhasePoint}
open FirstEquality (power power_plus power_le)
open Interior (marks overhead)
open Admission (Sources extract origin witnesses Eligible Reaches Active trial valid domain)

open VelocityVolume (area)
open VelocityTest (keptSet)
open Admission (eligible domain_known ready request shift emptyBound)
open CoulombR3.Section2.Background
open Returns Exceptional
attribute [local irreducible] Density.move
variable {τ C₁ : ℝ} {i₀ j₀ u₀ : Fin n} {y₀ z₂ : H.verts}
    {l₀ l₁ : Ed a₀.q}

variable (fr : Frame F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ v C C₁ θ η τ k b m₁ r M₀ J₁ obs)
    {u : Test a₀}
open RepeatTree (Stage)
variable {e₀ f₀ : LocalEdge (obs.paths x₁)}
    (st : Stage F w A obs.hn (obs.hc x₁) β η k e₀ f₀ I₀ D₀ i₀ j₀ u₀)

def sizes (H : Full n) := Fintype.card (H.verts × H.verts)
def index (H : Full n) := (Fintype.equivFin (H.verts × H.verts)).symm

def Book (obs : Monitor.Observation F w A D Z Λ (monitor F S₀ c₀ d₁ D₁ m₁ n) β X₀)
    (cal₀ : Calibration F.base) (d M ε θ v η : ℝ) (k b : ℕ)
    (G : Seeds.Book w (sizes (n:=n))) :=
  ∀ j, let t := index j.1.1 j.2
       Paid obs cal₀ d M ε θ v η k b j.1.2 t.1 t.2 (G j)

variable {G : Seeds.Book w (sizes (n:=n))}
    (bk : Book obs cal₀ d M ε θ v η k b G)

include bk in
lemma Book.costs (p₀ : limit F w A k η ≤ Seeds.choices K 0 n) :
    G.Costs obs cal₀ d M ε θ v k b (Seeds.choices K 0 n) := by
  intro j
  refine ⟨(bk j).1,?_⟩
  intro t₀ l
  exact ((bk j).2.1 t₀ l).trans (mul_le_mul_left p₀ _)

include fr
lemma book : ∃ G, Book obs cal₀ d M ε θ v η k b G := by
  choose G t using fun j : Specification.Cases w n (sizes) =>
    paid fr j.1.2 (index j.1.1 j.2).1 (index j.1.1 j.2).2
  exact ⟨G,t⟩

include bk in
theorem admits (h : Event obs x₁) : G.Admits obs cal₀ d M ε v η k b x₁ := by
  obtain ⟨e,f,I,D₀,i,j,u,st⟩ := choose fr h
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => D₀,fun _ _ => some (),by simp,?_⟩
  rintro ⟨⟩
  refine ⟨⟨I,st.gr⟩,fun H sub => ?_⟩
  have one : D₀.Adj i j := st.one
  have two : D₀.Adj i u := st.two
  have left := D₀.edge_vert one
  let y : H.verts := ⟨j,sub.1 (D₀.edge_vert one.symm)⟩
  let t : H.verts := ⟨u,sub.1 (D₀.edge_vert two.symm)⟩
  let idx := (index H).symm (y,t)
  refine ⟨idx,rfl,?_⟩
  intro member
  let ξ : (D₀.comap H.hom).verts := ⟨⟨i,sub.1 left⟩,left⟩
  refine ⟨ξ,none,by intro _ e;contradiction,?_⟩
  intro a₀ m co _ gp
  have eq : D₀ = graphOf a₀ := by rw [graphOf,(Mode.specified.inj m).1,Specification.within sub]
  have z : a₀.ξ.val.val = i := congrArg Subtype.val (LaunchCost.identify m).2
  refine captured fr st eq z (y:=y) (y₀:=t) rfl rfl (LaunchCost.identify m).1 member co gp ?_
  have a := bk ⟨⟨H,a₀⟩,idx⟩
  dsimp only at a
  simpa only [idx,Equiv.apply_symm_apply] using a

def budget (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (k : ℕ) (η : ℝ) := (limit F w A k η).toReal + 1

omit fr in
lemma nn (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (k : ℕ) (η : ℝ) : 0 ≤ budget F w A k η := by unfold budget; positivity

theorem suffices_test :
    Seeds.Suffices obs cal₀ d M ε θ v η k b 4 (budget F w A k η) 0 0
      (Subtype.val '' {x | Event obs x}) := by
  obtain ⟨G,bk⟩ := book fr
  refine ⟨sizes,G,?_,bk.costs ?_,?_⟩
  · intro H
    have u : (Fintype.card H.verts:ℝ) ≤ 2^Fintype.card H.verts := by
      exact_mod_cast (Nat.lt_two_pow_self (n:=Fintype.card H.verts)).le
    simp only [pow_zero,mul_one,budget,sizes,Fintype.card_prod,Nat.cast_mul]
    rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
    exact (mul_self_le_mul_self (by positivity) u).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left ENNReal.toReal_nonneg))
  · rw [Seeds.choices,pow_zero,mul_one,budget]
    exact le_trans (ENNReal.ofReal_toReal (by unfold limit;finiteness)).symm.le
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  rintro _ ⟨x,y,rfl⟩
  exact ⟨x,rfl,admits fr bk y⟩

end
end CoulombR12.RepeatCost
