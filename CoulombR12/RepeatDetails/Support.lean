import CoulombR12.RepeatDetails.Outreach

/-! At least three quarters of the threshold mass persists at admissible dates in the topological support, strictly outside the lag window. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RepeatDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open SimpleGraph PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)
open Reduction
open VelocityTest (name name_ne logOK keptSet)
open Seeds (Compatible graphOf internal)
variable {I₀ J₀ H : Full n} {a₀ : Specification.Route w H}
    {e₁ e₂ : Sym2 (Fin n)}
    (caps : 4*w.α < min A.κ (10*A.a))
    (ep : 0 < η)

open TreeVolume (here)
open VelocityTest (on_interval)
open PinMoment (pin)
variable {N R : ℝ}

def visits (e : LocalEdge B) (T : ℝ) (A : Graph.Settings) (s : ℝ) :=
  {t | t ∈ Icc (-B.pulseInitialWindow e.left e.right A.Tbar) B.t₁ ∧
    t ∈ (e.omega T A.Tbar A.A).support ∧
    VelocityTest.lag n < |t-s| ∧ Pins.scaleAt e t ≤ target n}

include tr in
theorem supported (out₁ : Outbound F A B) (ht : s ∈ Icc (-A.Tbar) T)
    (hit : B.N^(-(1/1000:ℝ)) ≤ Rt e T A.Tbar A.A B.t₁) :
    3/4*B.N^(-(1/1000:ℝ)) ≤ (e.omega T A.Tbar A.A).real (visits e T A s) := by
  rw [Rend _ _ _ _ tr.pos.le] at hit
  let μ := e.omega T A.Tbar A.A
  have law := Sync.omega_law e tr.setup.h0 F.base.hT A.tp A.ap tr.setup.n₃
  let : IsFiniteMeasure μ := law.finite
  let E := {t | VelocityTest.lag n < |t-s|}
  have h : B.N^(-(1/1000:ℝ)) ≤ μ.real E := by
    have b : BddBelow ((fun t₀ => μ.real {t | VelocityTest.lag B.N < |t-t₀|}) '' Icc (-A.Tbar) T) := by
      refine ⟨0,?_⟩
      rintro _ ⟨y,_,rfl⟩
      exact measureReal_nonneg
    exact hit.trans (csInf_le b ⟨s,ht,by rw [tr.setup.size];rfl⟩)
  let U := E ∩ (Icc (-B.pulseInitialWindow e.left e.right A.Tbar) B.t₁ ∩ μ.support)
  have eq : μ.real E = μ.real U := by
    apply measureReal_congr
    filter_upwards [on_interval law,Measure.support_mem_ae (μ:=μ)] with t l m
    exact (and_iff_left (show t ∈ Icc (-B.pulseInitialWindow e.left e.right A.Tbar)
      B.t₁ ∩ μ.support from ⟨l,m⟩)).symm
  have sub : U ⊆ visits e T A s ∪ {t | target n < Pins.scaleAt e t} := by
    rintro t ⟨l,u,m⟩
    exact (le_or_gt (Pins.scaleAt e t) (target n)).imp (fun z => ⟨u,m,l,z⟩) id
  have k := (h.trans_eq eq).trans ((measureReal_mono sub).trans (measureReal_union_le _ _))
  change _ ≤ μ.real (visits e T A s)
  have j : μ.real {t | target n < Pins.scaleAt e t} ≤ _ := out₁ e
  linarith only [k,j]

include tr in
theorem choose (out₁ : Outbound F A B) (ht : s ∈ Icc (-A.Tbar) T)
    (hit : B.N^(-(1/1000:ℝ)) ≤ Rt e T A.Tbar A.A B.t₁) : (visits e T A s).Nonempty := by
  have h := supported tr out₁ ht hit
  by_contra! z
  rw [z,measureReal_empty] at h
  exact (by positivity [B.hN] : 0 < 3/4*B.N^(-(1/1000:ℝ))).not_ge h

end
end CoulombR12.RepeatDetails
