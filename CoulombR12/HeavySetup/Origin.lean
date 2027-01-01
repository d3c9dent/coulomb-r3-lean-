import CoulombR12.HeavySetup.Incident

/-! Produce the comparison center and both dyadic bounds from the original pins. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.HeavySetup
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
open TwoChords.Residence (base)
open Spread (PairBin)
set_option synthInstance.maxSize 900
open CoulombR3.Section4.Marginal (trial)
open TwoObserved (Peak)
set_option synthInstance.maxSize 1800
variable {n k : ℕ} {a σ H D d M Q Y m₀ : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ₁}
    {U : Full n} {r : Route w U} {g : Mount r} {c : Pick r}
    {e : LocalEdge h.P} {i j : Fin n}
    {p : Core r.q r.J → RoughPin} {x : PhasePoint}

/-- The untransformed heavy pin data. The pin error is taken at the actual
box scale. Neither an estimate for new paths nor a comparison setup is an input. -/
structure Origin (h : History F w A n μ₁) (g : Mount r)
    (cal : Calibration F.base) (D d m₀ M Q : ℝ) (p : Core r.q r.J → RoughPin)
    (x : PhasePoint) : Prop where
  source : Source h r cal d m₀
  host : h.G = Seeds.graphOf r
  edge : ∃ e : LocalEdge h.P, h.o = some e ∧ g.Attached e ∧
    (n:ℝ)^μ₀ ≤ PairKernel.mass F.base A e ∧
    (n:ℝ)^M ≤ PairKernel.mass F.base A e ∧ PairKernel.mass F.base A e ≤ 2*(n:ℝ)^M ∧
    e.initialScale ≤ Q ∧ Q ≤ 2*e.initialScale ∧
    (h.P.N^(-A.ψ/100) ≤ Angles.primary e → (p g.slot).1 ∈ Dates.band e m₀) ∧
    x = history h.P (AnchorFlight.date g.toFrame p) e.left
  dates : ∃ Λ, Dates.Ready cal A w.p Λ d m₀ h.P
  upper : (p g.slot).1 ≤ h.P.t₁
  anchor : AnchorFlight.accurate g.toFrame h.P (code r) p
  close : g.toFrame.PinsCloseOnInterval F.extended h.P (code r) p (2*boxScaleP0 n D)

lemma scaled (h : History F w A n μ₁) (ds : 3*D ≤ 2*μ₁) :
    2*boxScaleP0 n D ≤ 2*TwoObserved.rad n := by
  have vn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from le_trans (by decide) h.hn)
  rw [boxScaleP0,←Real.rpow_add (zero_lt_one.trans_le vn)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le vn (add_le_add_right ds _)) (by norm_num)

namespace Origin
variable (q : Origin h g cal D d m₀ M Q p x)
include q

lemma peak : TwoObserved.Peak h g M Q := by
  obtain ⟨e,o,t,_,m,b,u,v,_⟩ := q.edge
  exact ⟨e,o,t,m,b,u,v⟩

lemma center (u : Uniform F w A n) (ds : 3*D ≤ 2*μ₁) :
    MeasuredChord.Center F w cal A (spanR F.base w.β) m₀ Q g h.P p x := by
  obtain ⟨e,o,t,a,m,b,y,v,band,at_x⟩ := q.edge
  obtain ⟨Λ,l⟩ := q.dates
  have m := (h.mode.2 e o).1
  rw [q.host] at m
  have off := q.source.off _ m
  rw [name,Reduction.labels_inverse] at off
  refine ⟨e,Λ,d,m₀,l,off,?_,q.upper,band,y,at_x⟩
  refine ⟨u.data h,?_,t.1,t.2,first q.host o t,second q.host o t,other q.host o t,
    fun i t ht => VelocityPath.bounded (u.bound h) h.hn (code r i) ht,q.anchor,?_⟩
  · rw [h.count]
    exact a.trans_eq (Graph.weight_eq h.tr.setup.toSetup (B:=F.base) h.tr.first.mem.2 A e)
  intro i hi
  exact ⟨(q.close i hi).1,(q.close i hi).2.trans (scaled h ds)⟩

end Origin

end
end CoulombR12.HeavySetup
