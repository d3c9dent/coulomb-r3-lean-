import CoulombR12.Selection.Charge

/-! Speed and primary height use only two logarithmic indices per mark. -/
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


def levels (n : ℕ) := ⌈Real.logb 2 (n:ℝ)⌉₊+1

abbrev Scale (n : ℕ) := Fin (levels n)

lemma shell {p y : ℝ} (np : 0 < (n:ℝ)) (pp : 0 < p) (lo : p ≤ y) (hi : y ≤ n*p) :
    ∃ i : Scale n, y ∈ Icc (Initial.dyad p i.val) (2*Initial.dyad p i.val) := by
  obtain ⟨i,a,b⟩ := Initial.shell pp lo
  have m : (2:ℝ)^i ≤ n := le_of_mul_le_mul_right (a.trans hi) pp
  have q : (i:ℝ) ≤ Real.logb 2 n :=
    (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) np).mpr (by simpa using m)
  have v : i ≤ ⌈Real.logb 2 (n:ℝ)⌉₊ := by exact_mod_cast q.trans (Nat.le_ceil _)
  exact ⟨⟨i,Nat.lt_succ_of_le v⟩,a,b.le⟩

abbrev Codes (q₀ : Branch H) (U : Set (Sym2 (Fin n))) :=
  ↥(Anchors.marks q₀ U) → Scale n × Scale n

def get (q₀ : Branch H) (U : Set (Sym2 (Fin n))) (l : Codes q₀ U) (j : Ed q₀) : Scale n × Scale n :=
  if h : j ∈ Anchors.marks q₀ U then l ⟨j,h⟩ else
    (⟨0,Nat.zero_lt_succ _⟩,⟨0,Nat.zero_lt_succ _⟩)

def decode (hp : 0 < (n:ℝ)) (q₀ : Branch H) (U : Set (Sym2 (Fin n))) (l : Codes q₀ U) :
    Volume.Shell q₀ where
  speed j := Initial.dyad (n:ℝ)⁻¹ (get q₀ U l j).1.val
  height j := Initial.dyad 1 (get q₀ U l j).2.val
  pos _ := by unfold Initial.dyad; exact mul_pos (by positivity) (inv_pos.mpr hp)
  hp _ := by unfold Initial.dyad; exact mul_pos (by positivity) one_pos

lemma scales (s : Dates.Ready cal A w.p Λ d M P)
    (tiny : w.p.nu < A.ψ/10^8) (narrow : A.ψ < 1/1000) (th : ExteriorBounds.Thresh cal w A n)
    (c : Compatible w B A k hn hc a₀) (hp : 0 < (n:ℝ)) :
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
  simpa only [decode,get,dite_eq_left m] using h ⟨j,m⟩

end
end CoulombR12.Selection
