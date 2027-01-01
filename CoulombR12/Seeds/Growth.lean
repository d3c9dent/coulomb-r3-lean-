import CoulombR12.Seeds.Choice
import CoulombR3.Section3.SeedGrowth

/-! Enlargement and exterior presence at the stated graph weights. -/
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

open Passages.Graph (sums)
variable {u : ℝ} {l₀ : Sym2 (Fin n) → LocalEdge P}

structure Grown (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (β η : ℝ) (k : ℕ) (l₀ : Sym2 (Fin n) → LocalEdge P) (I D : Full n) : Prop where
  done : Ended n η w.α β (sums B A l₀ P.t₁) w.g k I D
  rank : Extraction.index B A l₀ D < w.g
  heavy : (n:ℝ)^(-2:ℝ) ≤ Extraction.massOf B A P.t₁ l₀ D

lemma Grown.seed (p : Grown w B A β η k l₀ I₀ D₀) :
    Extraction.Seed B A w (lim w.g k η) P.t₁ l₀ D₀ :=
  ⟨p.done.2.2.2.1,p.done.2.2.2.2.1,p.rank.le.trans (Specification.below_R w),p.heavy⟩

def Growth (w : Coordinates.Range) (D Z β η : ℝ) (k n : ℕ) :=
  ∀ {B : VlasovBackground} {A : Graph.Settings} {P : GroupSystem n}
    {hn : 3 ≤ n} {l₀ : Sym2 (Fin n) → LocalEdge P},
    Extraction.Stage B A w D Z P.t₁ hn l₀ → 0 ≤ A.ζ →
    ∀ I : Full n, Reduction.Seed n (sums B A l₀ P.t₁) k I →
      ∃ D₀ : Full n, Grown w B A β η k l₀ I D₀

attribute [local semireducible] Coordinates.Range.g Coordinates.Range.R

lemma growth (w : Coordinates.Range) (et : 0 < η) (bp : 0 < β)
    (small : w.α < 1/10^7*((w.g:ℝ)+1)^(-4:ℤ)) (k : ℕ) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, Growth w D Z β η k n := by
  filter_upwards [grow_of_control w.hk w.hd w.hd' w.hu k et bp w.ha small] with Z h
  intro D dp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h D dp)] with n v
  intro B A P hn f pr zp I s
  have o : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨D,i,t,u⟩ := v (flags B A.ψ f) (Real.one_le_rpow o zp)
    (sums B A f P.t₁) (fun j => (pr.setup.total_pos B A (f j) pr.date).le)
    (Graph.stamps B A hn f P.t₁) (fun _ _ => measureReal_nonneg)
    (fun j => pr.setup.sum_stamps B A (f j) pr.date _) pr.bound _ s
  exact ⟨D,i,t,u⟩

def pool (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (ε D Z : ℝ) (hn : 3 ≤ n) (l₀ : Sym2 (Fin n) → LocalEdge P) (I : Full n) :=
  Pins.underlying (Extraction.pool w B A ε D Z P.t₁ hn l₀ I (Extraction.specified w n))

lemma mem (m : H ∈ pool w B A ε D Z hn l₀ D₀) :
    D₀ ≤ H ∧ Pins.rankH (flags B A.ψ l₀) H < w.g ∧
    ∀ e ∈ H.edgeSet, e ∉ D₀.edgeSet → ¬H.spanningCoe.IsBridge e →
      (n:ℝ)^(-4*w.α) ≤ sums B A l₀ P.t₁ e := by
  obtain ⟨X,t,rfl⟩ := (Pins.underlying_iff _ _).mp m
  exact ⟨t.1,t.2.1,fun e h m v => t.2.2.2.2.1 e ⟨h,m,v⟩⟩

def Allowed (B : VlasovBackground) (A : Graph.Settings) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) {J : H.coe.Subgraph} (cut : Option (Sym2 J.verts)) :=
  ∀ e, cut = some e → e ∈ cyclic J.coe ∧
    ¬Marks.marked B A.ψ (edge H hn hc (embedEdge J e)) ∧
    (∀ j ∈ (J.map H.hom).edgeSet, Marks.marked B A.ψ (labels hn hc j) →
      Ordering.cost B A H hn hc (embedEdge J e) ≤ 1)

theorem Grown.permit (p : Grown w B A β η k (labels hn hc) I₀ D₀)
    (l : P.N = n) (ep : η ≤ w.p.nu)
    (m : H ∈ pool w B A ε D Z hn (labels hn hc) D₀)
    {cut : Option (Sym2 (D₀.comap H.hom).verts)} (a : Allowed B A hn hc cut) :
    Ordering.SeedInfo w B A β k hn hc (D₀.comap H.hom) cut := by
  obtain ⟨h,_,u⟩ := mem m
  refine ⟨⟨I₀,η,ep,?_⟩,?_,a⟩
  · rw [Specification.within h,l]
    exact p.done
  rw [Specification.within h,l]
  simpa only [neg_mul] using u

end
end CoulombR12.Seeds
