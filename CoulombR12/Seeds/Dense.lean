import CoulombR12.Seeds.Source

/-! Cyclic exterior edges meet the physical weight threshold with exponent four times alpha. -/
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

open Passages.Graph (boost boosted gain raised realMass toll)
structure Room (w : Coordinates.Range) (A : Graph.Settings) : Prop where
  cap : (4*w.α) < A.κ
  gain : (4*w.α)+A.κ ≤ Monitor.α₀

lemma physical {e : LocalEdge P} (s : Graph.Setup P) (l : Room w A)
    (off : ¬Marks.marked B A.ψ e)
    (h : P.N^(-(4*w.α)) ≤ Graph.total B A e P.t₁) :
    P.N^(-Monitor.α₀) ≤ Marks.weight e B.T A.Tbar A.A := by
  have n₁ : 1 < P.N := by linarith [s.n₃]
  rw [Graph.total,ite_eq_right off] at h
  rw [←s.real_end B A e]
  by_cases a : realMass B A e P.t₁ < raised B A e P.t₁
  · obtain ⟨c,b⟩ := boosted a
    have q : P.N^(-A.κ) < e.initialScale := by
      by_contra! t
      have a₀ := h.trans c
      rw [Graph.toll,ite_eq_left t] at a₀
      exact (Real.rpow_lt_rpow_of_exponent_lt n₁ (show -A.κ < -(4*w.α) by
        linarith [l.cap])).not_ge a₀
    have u := (s.gain_bounds B A e P.t₁).2.trans (min_le_right ..)
    have v : gain B A e P.t₁ ≤ P.N^A.κ := by
      refine u.trans ?_
      rw [Real.rpow_neg (by linarith : 0 ≤ P.N)] at q
      exact inv_le_of_inv_le₀ (by positivity) q.le
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos P.hN A.κ)
    rw [← Real.rpow_add P.hN]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le n₁.le ?_) ((h.trans b).trans
      (mul_le_mul_of_nonneg_right v measureReal_nonneg))
    linarith [l.gain]
  exact (Real.rpow_le_rpow_of_exponent_le n₁.le
    (show -Monitor.α₀ ≤ -(4*w.α) by linarith [l.gain,l.cap,
      (show 0 ≤ (4*w.α) by have := w.ha; positivity)])).trans (h.trans (le_of_not_gt a))


lemma on_cycle {e : Sym2 H.verts} (m : e ∈ cyclic H.coe) (no : e ∉ a₀.J.edgeSet) :
    embedEdge H e ∈ H.edgeSet ∧ embedEdge H e ∉ (graphOf a₀).edgeSet ∧
    ¬H.spanningCoe.IsBridge (embedEdge H e) := by
  obtain ⟨C,⟨v,p,h,rfl⟩,e₀⟩ := cyclic_iff.mp m
  let f : H.coe →g H.spanningCoe := ⟨Subtype.val,fun a => a⟩
  have hit : embedEdge H e ∈ (p.map f).edges := by
    rw [SimpleGraph.Walk.edges_map]
    exact List.mem_map.mpr ⟨_,(@List.mem_toFinset _ (@Sym2.instDecidableEq _ (fun i j => Classical.propDecidable (i=j))) _ _).mp e₀,rfl⟩
  have mem := (p.map f).edges_subset_edgeSet hit
  refine ⟨mem,?_,fun b => (SimpleGraph.isBridge_iff_forall_cycle_notMem mem).mp b _
    (h.map (show Function.Injective f from Subtype.val_injective)) hit⟩
  rw [graphOf,SimpleGraph.Subgraph.edgeSet_map]
  rintro ⟨y,z,t⟩
  exact no (embed_inj H t ▸ z)

lemma weight (l : Room w A) (a₁ : Accepted F w cal₀ A Λ β d M ε D Z k b a₀ u hn hc t₁)
    {e : Sym2 H.verts} (m : e ∈ cyclic H.coe) (no : e ∉ a₀.J.edgeSet)
    (off : ¬Marks.marked F.base A.ψ (edge H hn hc e)) :
    (n:ℝ)^(-Monitor.α₀) ≤ Graph.values F.base A (labels hn hc) (embedEdge H e) := by
  obtain ⟨g,h,i⟩ := on_cycle (a₀:=a₀) m no
  rw [←a₁.sample.data.size]
  exact physical a₁.sample.data.setup l off (a₁.compat.seed.present _ g h i)

end
end CoulombR12.Seeds
