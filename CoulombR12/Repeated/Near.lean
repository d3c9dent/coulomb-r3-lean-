import CoulombR12.Repeated.Outreach
import CoulombR3.Section3.SpeedShear

/-! Separation for the cast trajectories at both signs of observation time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Repeated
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

open TreeVolume (actual small_dist here vel_scale allowance_pos)
open PinMoment (pin)

include tr in
lemma actual_spread (bd : Binned.Bound F w A B)
    (ht : t ∈ Icc (-B.pulseInitialWindow e.left e.right A.Tbar) B.t₁) :
    ‖(actual B e.left t).1-(actual B e.right t).1‖ ≤
      (1+spanR F.base w.β)*B.r e.left e.right (pin t) := by
  have nn := tr.pos.le
  have k := bd _ _ e.property.2.2 _ (show pin t ∈ Icc 0 B.t₁ from
    ⟨le_max_right ..,max_le ht.2 nn⟩)
  let u := B.vRel e.left e.right (pin t)
  let Q := B.qScale e.left e.right
  let R := B.r e.left e.right
  have qp : 0 < Q (pin t) := (Real.rpow_pos_of_pos B.hN _).trans_le k.lower
  have rp : 0 ≤ R (pin t) := norm_nonneg _
  have a : |min t 0| * Q (pin t) ≤ R (pin t) := by
    rcases le_total t 0 with b|b
    · rw [min_eq_left b,abs_of_nonpos b]
      apply (le_div_iff₀ qp).mp
      rw [show pin t = 0 from max_eq_right b]
      exact (neg_le.mp ht.1).trans (min_le_right ..)
    rwa [min_eq_right b,abs_zero,zero_mul]
  have c : 1 ≤ spanR F.base w.β := (boundsR _ _).1
  have d : ‖u‖ ≤ spanR F.base w.β * Q (pin t) := vel_scale c k.phase.2.2
  have l : ‖min t 0 • u‖ ≤ spanR F.base w.β * R (pin t) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left d (abs_nonneg _)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left a (zero_le_one.trans c))
  change ‖B.x e.left (pin t) + min t 0 • B.v e.left (pin t) -
       (B.x e.right (pin t) + min t 0 • B.v e.right (pin t))‖ ≤ _
  rw [add_sub_add_comm,←smul_sub,add_mul,one_mul]
  exact (norm_add_le ..).trans (add_le_add le_rfl l)

include tr
lemma second_near (bd : Binned.Bound F w A B)
    (paid : (1+spanR F.base w.β) * here n ≤ TreeVolume.allowance n)
    (out₁ : Outbound F A B) (ht : s ∈ Icc (-A.Tbar) T)
    (hit : B.N^(-(1/1000:ℝ)) ≤ Rt e T A.Tbar A.A B.t₁) :
    ∃ t ∈ Icc (-A.Tbar) B.t₁, VelocityTest.lag n ≤ |t-s| ∧
      ‖(actual B e.left t).1-(actual B e.right t).1‖ ≤ 2*TreeVolume.allowance n := by
  obtain ⟨t,l,f,j⟩ := second_time tr out₁ ht hit
  have a : min (max t 0) B.t₁ = pin t := min_eq_left (max_le l.2 tr.pos.le)
  unfold Pins.scaleAt at j
  rw [a] at j
  refine ⟨t,⟨(neg_le_neg (min_le_left ..)).trans l.1,l.2⟩,f.le,
    (actual_spread tr bd l).trans ?_⟩
  have y : 1 ≤ spanR F.base w.β := (boundsR _ _).1
  refine (mul_le_mul_of_nonneg_left (small_dist B _ _ _ (by exact_mod_cast (show 1 ≤ n by omega) : 1 ≤ (n:ℝ)) j) (by linarith)).trans (paid.trans ?_)
  linarith [allowance_pos (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ))]

end
end CoulombR12.Repeated
