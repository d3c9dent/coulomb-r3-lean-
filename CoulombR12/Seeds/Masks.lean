import CoulombR12.Seeds.Transport

/-! Dyadic labels and finite masks for a prescribed graph and retained root. -/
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
lemma marked (a₀ : Specification.Route w H) :
    (Anchors.marks a₀.q a₀.F).card ≤ w.g := by
  apply le_trans _ (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_lt a₀.small))
  apply Finset.card_le_card
  intro e m
  have t := (Anchors.mark e).mp m
  obtain ⟨j,h,k⟩ := a₀.kept (label a₀.q e) t
  obtain rfl := TreeVolume.label_injective a₀.q h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,t,Set.notMem_empty _⟩

abbrev Masks (a₀ : Specification.Route w H) :=
  Finset (Ed a₀.q) × Subtree a₀.q × Subtree a₀.q × Codes a₀.q a₀.F


lemma count_le (a₀ : Specification.Route w H) :
    Fintype.card (Masks a₀) ≤ Selection.count w a₀.q := by
  have c := Fintype.card_le_of_injective _ (edges_inj a₀.q)
  rw [Fintype.card_finset] at c
  simp only [Masks,Codes,Scale,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_fin,Fintype.card_finset,Selection.count]
  have p : 1 ≤ levels n := Nat.succ_pos _
  have e : (levels n * levels n) ^ (Anchors.marks a₀.q a₀.F).card ≤ levels n ^ (2*w.g) := by
    rw [← sq,←pow_mul]
    exact Nat.pow_le_pow_right p (Nat.mul_le_mul_left _ (marked a₀))
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul c (Nat.mul_le_mul c e))) ?_
  rw [← mul_assoc,←mul_assoc,←mul_pow,←mul_pow]
  exact le_rfl

lemma scales (s : Dates.Ready cal A w.p Λ d M P)
    (tiny : w.p.nu < A.ψ/10^8) (narrow : A.ψ < 1/1000) (th : ExteriorBounds.Thresh cal w A n)
    (c : Compatible w B A β k hn hc a₀) (hp : 0 < (n:ℝ)) :
    ∃ l : Codes a₀.q a₀.F, Volume.OnShell (decode hp a₀.q a₀.F l) a₀.F hn hc := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have p (j : ↥(Anchors.marks a₀.q a₀.F)) :
      ∃ i : Scale n × Scale n,
        let e := edge H hn hc j.val.val
        e.initialScale ∈ Icc (Initial.dyad (n:ℝ)⁻¹ i.1.val) (2*Initial.dyad (n:ℝ)⁻¹ i.1.val) ∧
        (¬paired a₀.q j.val → primary e ∈ Icc (Initial.dyad 1 i.2.val) (2*Initial.dyad 1 i.2.val)) := by
    let e := edge H hn hc j.val.val
    have tag : Marks.marked B A.ψ e :=
      (c.dist _ (mem_label a₀.span j.val)).mpr ((Anchors.mark j.val).mp j.2)
    have low : (n:ℝ)⁻¹ ≤ e.initialScale := by
      rw [← Real.rpow_neg_one,←s.size]
      exact (Real.rpow_le_rpow_of_exponent_le s.jump.one (by norm_num : (-1:ℝ) ≤ -(1/3))).trans
        (s.floor e)
    have high : e.initialScale ≤ (n:ℝ)*(n:ℝ)⁻¹ := by
      rw [mul_inv_cancel₀ hp.ne']; exact min_le_left ..
    obtain ⟨i,t⟩ := shell hp (by positivity) low high
    by_cases u : paired a₀.q j.val
    · exact ⟨(i,⟨0,Nat.zero_lt_succ _⟩),t,fun b => (b u).elim⟩
    have v : ¬Extraction.block B A w a₀.i e := by
      intro m
      apply u
      unfold Volume.paired
      rw [c.res.gen.pairs]
      exact Pruning.mem_pairs.mpr ⟨edgeSet_mono a₀.span j.val.2,m⟩
    have r : 1 ≤ primary e := by
      have le := lt_of_not_ge (fun l => v ⟨tag,l⟩)
      exact (Real.one_le_rpow s.jump.one
        (mul_nonneg (by norm_num) (Scales.pos w _).le)).trans le.le
    have h : primary e ≤ (n:ℝ)*1 := by
      rw [mul_one,←Real.rpow_one (n:ℝ)]
      exact (Cuts.height s tiny th tag).trans (Real.rpow_le_rpow_of_exponent_le nn (by linarith))
    obtain ⟨q,m⟩ := shell hp zero_lt_one r h
    exact ⟨(i,q),t,fun _ => m⟩
  choose l h using p
  refine ⟨l,?_⟩
  intro j z
  have m := (Anchors.mark j).mpr z
  simpa only [decode,Selection.get,dite_eq_left m] using h ⟨j,m⟩


end
end CoulombR12.Seeds
