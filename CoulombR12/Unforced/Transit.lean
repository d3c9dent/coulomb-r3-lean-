import CoulombR12.Flight.Hit

/-! Smooth comparison on either side of a prescribed impulse, with a volume-preserving reset. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Unforced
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
open TreeVolume
open Primitive (Signal Accurate full)
open Flight (Billed)
open Comparison (region bound)
open LaunchTest (actual ordinary fine coarse test)
open scoped Interval
variable {p : RoughPin} {z : PhasePoint} {g : ℝ → R3} {P : Density T}
    {τ Q y₀ u ξ : ℝ} {U : Pins.Calibration} {K₀ : KeplerSolution}
    {r₀ : LocalEdge B} {H : Force T}
attribute [local irreducible] Force.go

def travel (F : FlowData a T) (ig : Integrable g) (z : PhasePoint) (t : ℝ) :=
  ((Window.canonical F.toDensity).flow (Primitive.center F) ig.integrableOn).atPhase z t

lemma zero (F : FlowData a T) (ig : Integrable g) (z : PhasePoint) :
    travel F ig z 0 = z := RoughIntegralFlow.initial _ (Primitive.center F) z

lemma travel_volume (F : FlowData a T) (ig : Integrable g) :
    MeasurePreserving (fun z => travel F ig z T) volume volume :=
  (Window.canonical F.toDensity).flow_measurePreserving (Primitive.center F)
    (right_mem_Icc.mpr ((Primitive.center F).1.trans F.origin.2)) ig.integrableOn
    (fun r _ => Local.canonical_sym F.toDensity r)

def reset (F : FlowData a T) (ig : Integrable g) (z : PhasePoint) :=
  F.toDensity.move T 0 (travel F ig z T)

lemma reset_volume (F : FlowData a T) (ig : Integrable g) :
    MeasurePreserving (reset F ig) volume volume := by
  have h := ((0 : Force T).preserves F.toDensity (right_mem_Icc.mpr F.origin.2)
    (left_mem_Icc.mpr F.origin.2)).comp (travel_volume F ig)
  rw [Force.zero_go] at h
  exact h

theorem follow (F : FlowData a T) (ig : Integrable g) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    dist (travel F ig z t) (F.toDensity.move s t (travel F ig z s)) ≤
      (∫ r in uIoc s t, ‖g r‖) * growth F.toDensity := by
  let U := Window.canonical F.toDensity
  let G : Force T := ⟨g,ig.integrableOn⟩
  let x := travel F ig z
  let y := ((U.flow hs (0 : Force T).int).atPhase (x s))
  have sub : Icc 0 T ⊆ Icc (-a) T := Icc_subset_Icc (Primitive.center F).1 le_rfl
  have cx : ContinuousOn x (Icc 0 T) :=
    ((U.flow (Primitive.center F) ig.integrableOn).continuousOn z).mono sub
  have cy : ContinuousOn y (Icc 0 T) := (U.flow hs (0 : Force T).int).continuousOn _
  let K := max 1 U.lip
  have kn : 0 ≤ K := zero_le_one.trans (le_max_left ..)
  let V := ∫ r in uIoc s t, ‖g r‖
  have vn : 0 ≤ V := integral_nonneg fun _ => norm_nonneg _
  let f := fun r => U.phase g r (x r)
  let b := fun r => U.phase (0 : Force T).g r (y r)
  have eq (r) (hr : r ∈ Icc 0 T) : x r = x s + ∫ v in s..r, f v :=
    (U.flow (Primitive.center F) ig.integrableOn).restart_equation (Primitive.center F)
      (fun _ => U.phase_integrable ig.integrableOn) z (sub hs) (sub hr)
  rw [←Force.zero_go,Force.go_eq _ _ hs ht,dist_eq_norm]
  have u : uIcc s t ⊆ Icc 0 T := uIcc_subset_Icc hs ht
  refine le_trans (b:=V * Real.exp (K * |t-s|)) ?_ ?_
  · change ‖x t - y t‖ ≤ _
    apply rough_gronwall_unordered (left_mem_uIcc (a:=s) (b:=t)) kn vn
      (((cx.sub cy).norm).mono u) _ _ right_mem_uIcc
    intro v hv
    have w := uIcc_subset_Icc hs (u hv)
    have i : IntervalIntegrable f volume s v :=
      ((U.phase_integrable G.int cx).mono_set w).intervalIntegrable
    have j : IntervalIntegrable b volume s v :=
      ((U.phase_integrable (0 : Force T).int cy).mono_set w).intervalIntegrable
    have k : IntervalIntegrable (fun r => K * ‖x r-y r‖) volume s v :=
      ((continuousOn_const.mul (cx.sub cy).norm).mono w).intervalIntegrable
    have e : x v-y v = ∫ r in s..v, f r-b r := by
      rw [intervalIntegral.integral_sub i j,eq v (u hv)]
      have a₁ : y v = x s + ∫ r in s..v, b r :=
        (U.flow hs (0 : Force T).int).equation _ _ (u hv)
      rw [a₁,add_sub_add_left_eq_sub]
    have d := setIntegral_mono_on (i.sub j).norm.def' (k.def'.add ig.norm.integrableOn)
      measurableSet_uIoc (fun r _ => by
        simpa only [G,show (0 : Force T).g = fun _ => 0 from rfl,sub_zero] using!
          Force.phase_diff U G 0 r (x r) (y r))
    rw [integral_add' k.def' ig.norm.integrableOn] at d
    have o : uIoc s v ⊆ uIoc s t := Ioc_subset_Ioc
      (le_min (min_le_left ..) hv.1) (max_le (le_max_left ..) hv.2)
    have p : (∫ r in uIoc s v, ‖g r‖) ≤ V :=
      setIntegral_mono_set ig.norm.integrableOn (Eventually.of_forall fun _ => norm_nonneg _)
        o.eventuallySubset
    simp only [Pi.sub_apply]
    rw [e,add_comm]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (d.trans (add_le_add le_rfl p))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩) kn)) vn

end
end CoulombR12.Unforced
