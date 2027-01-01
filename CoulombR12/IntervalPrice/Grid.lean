import CoulombR12.IntervalPrice.Fee

/-! A finite grid of physical root times for a paired distinguished edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalPrice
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
open Seeds (invFactor treeLaw clocks raw)
open WindowTest (renew moved moved_bound)
variable {μ : Sym2 (Fin n) → Measure ℝ} {y₁ : State n} {u : Test a₀}
    {J₂' : Set ℝ} {m : MeasurableSet T₁}
open IntervalEvent (slice installment Hit Duo)
open Specification (Core)
variable (rk : graphNullity (graphOf a₀).coe = 0)
    {j₂ j₃ : Ed a₀.q} {s₁ s₂ : ℝ}
    {e f₀ : LocalEdge P} {p₀' : LocalTestParams}
open IntervalTail (span bill Costs)
open IntervalTree (seat trialAt either base)
open Passages.Angles (centre duration impact)
open VelocityTest (name)
variable {r₀ : ℝ} {p₁' : LocalTestParams} {W : ℝ}
    (tr : Monitor.Stopped F w A D Z Λ z₀ hn hc x₀)
    (reg : Dates.Ready cal₀ A w.p Λ d M P)
    (hit : Hit F A p₀' s₁ s₂ e) (adj : e.Adj f₀)
    (cost : Costs cal₀ A p₀' P.N) (low : d ≤ p₀'.nu) (sp : p₀'.a = w.p.a)
    (ht : t ∈ Seeds.useTimes w F.base A d M Z k b hn hc H a₀.free)
    (left : label a₀.q l₀ = name e)
    (right : label a₀.q j₂ = name f₀) (plain : ¬Marks.marked F.base A.ψ f₀)

open Flight (adjusted)
open VelocityTest (keptSet name_ne)
open IntervalCapture (stamp see Total)
variable (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (pair : Duo F w A β η k hn hc e f₀ I₀ (graphOf a₀))
    (compat : Compatible w F.base A β k hn hc a₀)


def radius (N : ℝ) (p : LocalTestParams) (Q : ℝ) := N^(-1+3*p.chi)/Q^2
def density (N : ℝ) (p : LocalTestParams) (Q : ℝ) := N^(1-3*p.chi)*Q^3
def counts (N : ℝ) (p : LocalTestParams) (Q : ℝ) := ⌈density N p Q⌉₊
def date (N : ℝ) (p : LocalTestParams) (Q : ℝ) (k : ℕ) := k / (counts N p Q : ℝ)
def Useful (N : ℝ) (p : LocalTestParams) (Q : ℝ) := 0 < Q ∧ N^p.nu ≤ density N p Q

lemma many (p : LocalTestParams) (W : ℝ) (nn : 1 ≤ N) (large : 8 ≤ N^p.nu)
    (v : N^(-(1/3:ℝ)+p.nu) ≤ 2*W) : Useful N p W := by
  have np := zero_lt_one.trans_le nn
  have qp : 0 < W := by linarith [lt_of_lt_of_le (Real.rpow_pos_of_pos np _) v]
  have x := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg np.le _) v 3)
    (Real.rpow_nonneg np.le (1-3*p.chi))
  rw [←Real.rpow_mul_natCast np.le,←Real.rpow_add np] at x
  have a := mul_le_mul_of_nonneg_right large (Real.rpow_nonneg np.le p.nu)
  rw [←Real.rpow_add np] at a
  have z : p.nu+p.nu ≤ 1-3*p.chi+(-(1/3:ℝ)+p.nu)*(↑(3:ℕ):ℝ) := by
    unfold LocalTestParams.chi
    push_cast
    linarith [p.hnu_pos]
  have u := a.trans ((Real.rpow_le_rpow_of_exponent_le nn z).trans x)
  refine ⟨qp,?_⟩
  unfold density
  linarith

lemma count (nn : 1 ≤ N) (ok : Useful N p₀' W) :
    1 ≤ density N p₀' W ∧ density N p₀' W ≤ (counts N p₀' W:ℝ) ∧
    (counts N p₀' W:ℝ)+1 ≤ 3*density N p₀' W := by
  have a := (Real.one_le_rpow nn p₀'.hnu_pos.le).trans ok.2
  refine ⟨a,Nat.le_ceil _,?_⟩
  unfold counts
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans a)]

lemma gap (nn : 1 ≤ N) (ok : Useful N p₀' W) (time : s ∈ Icc (0:ℝ) 1) :
    ∃ i ≤ counts N p₀' W, date N p₀' W i ∈ Icc 0 s ∧
      |date N p₀' W i-s| ≤ span N p₀' ∧
      W*|date N p₀' W i-s| ≤ radius N p₀' W := by
  let K := counts N p₀' W
  obtain ⟨h,g,_⟩ := count nn ok
  have kp : 0 < (K:ℝ) := zero_lt_one.trans_le (h.trans g)
  have q := ok.1
  have np := zero_lt_one.trans_le nn
  have u := mul_nonneg time.1 kp.le
  let i := ⌊s*K⌋₊
  have y : (i:ℝ) ≤ s*K := Nat.floor_le u
  have b : (i:ℝ) ≤ K := y.trans (mul_le_of_le_one_left kp.le time.2)
  have f : date N p₀' W i ≤ s := (div_le_iff₀ kp).mpr y
  have d₀ : |date N p₀' W i-s| ≤ (K:ℝ)⁻¹ := by
    rw [abs_of_nonpos (sub_nonpos.mpr f),neg_sub,date,←one_div,sub_le_iff_le_add,←add_div]
    exact (le_div_iff₀ kp).mpr (by linarith [show s*(K:ℝ) < (i:ℝ)+1 from Nat.lt_floor_add_one _])
  refine ⟨i,by exact_mod_cast b,⟨div_nonneg (Nat.cast_nonneg _) kp.le,f⟩,?_,?_⟩
  · rw [span,Real.rpow_neg np.le]
    exact d₀.trans (inv_anti₀ (Real.rpow_pos_of_pos np _) (ok.2.trans g))
  have v : (K:ℝ)⁻¹ ≤ (density N p₀' W)⁻¹ := inv_anti₀ (zero_lt_one.trans_le h) g
  apply (mul_le_mul_of_nonneg_left (d₀.trans v) q.le).trans_eq
  unfold density radius
  rw [show -1+3*p₀'.chi = -(1-3*p₀'.chi) by ring,Real.rpow_neg np.le]
  field_simp

end
end CoulombR12.IntervalPrice
