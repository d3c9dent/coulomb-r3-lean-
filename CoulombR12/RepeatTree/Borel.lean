import CoulombR12.RepeatTree.Tiny

/-! Measurability of the infimum over every excluded time window at the actual stopping clock. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatTree
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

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
open Primitive (full high)
open TreeVolume (Ed label)
variable {u z : Fin n} {C₀ : ℝ} {J : Full n} {l : ℕ} {y₁ r₁ : H.verts}

open FirstEquality (Known Fixed minValue minValue_meas fixed_label fixed_edge)
variable (len : a = A.Tbar)

include len in
lemma repeated {g : (x : X) → LocalEdge (obs.paths x)} (u : Fixed g) :
    Measurable fun x => Rt (g x) T A.Tbar A.A (obs.paths x).t₁ := by
  have h := Draws.book obs len
  let δ x := (obs.paths x).N ^ (-(3/100:ℝ))
  have l : -A.Tbar ≤ T := (neg_nonpos.mpr A.tp.le).trans F.origin.2
  let f (x : X) (z : ℝ) :=
    PrefixMass.mass ((g x).omega T A.Tbar A.A) (tailSet (δ x) z) (obs.paths x).t₁
  have d (x) : 0 ≤ δ x := Real.rpow_nonneg (obs.paths x).hN.le _
  have cf (x) : ContinuousOn (f x) (Icc (-A.Tbar) T) := by
    have law := Sync.omega_law (g x) (h.setup x).h0 F.base.hT A.tp A.ap (h.setup x).n₃
    let _ : IsFiniteMeasure ((g x).omega T A.Tbar A.A) := law.finite
    let _ : NullSingletonClass ((g x).omega T A.Tbar A.A) := law.null
    exact ((tails _ (d x)).comp
      (continuous_const.prodMk continuous_id : Continuous (fun z : ℝ => ((obs.paths x).t₁,z)))).continuousOn
  have eq : (fun x => Rt (g x) T A.Tbar A.A (obs.paths x).t₁) =
      fun x => minValue (-A.Tbar) T (f x) := by
    funext x
    have a := (Pins.firstMin_spec l (cf x)).1
    exact (show IsLeast (f x '' Icc (-A.Tbar) T) (minValue (-A.Tbar) T (f x))
      from ⟨⟨_,a.1,rfl⟩,by rintro _ ⟨y,m,rfl⟩; exact a.2 y m⟩).csInf_eq
  rw [eq]
  apply minValue_meas measurable_const measurable_const (fun _ => l) cf
  intro z mz _
  have md : Measurable δ := h.read.number.pow_const _
  have mt : Measurable fun x => (obs.paths x).t₁ := by
    simp_rw [←obs.stop];exact obs.clock.comp measurable_subtypeVal
  exact h.pulse u (E₀:=fun x => Iic (obs.paths x).t₁ ∩ tailSet (δ x) (z x))
    ((measurableSet_le measurable_snd (mt.comp measurable_fst)).inter
      (measurableSet_lt (md.comp measurable_fst) (measurable_snd.sub (mz.comp measurable_fst)).abs))

end
end CoulombR12.RepeatTree
