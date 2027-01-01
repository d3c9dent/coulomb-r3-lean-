import CoulombR12.Repeated.Alarm
import CoulombR3.Section3.SpeedFar

/-! The second visit is in the actual support interval, including its initial negative extension. -/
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

open TreeVolume (here)
open VelocityTest (on_interval)

def Outbound (_F : FlowData a T) (A : Graph.Settings) (B : GroupSystem n) :=
  ∀ e : LocalEdge B, (e.omega T A.Tbar A.A).real {t | here n ^2 < Pins.scaleAt e t} <
    B.N^(-(1/1000:ℝ))

theorem outbound (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings)
    (delta : w.δ' ≤ w.p.deltaStar) :
    ∀ᶠ n : ℕ in atTop, ∀ {B : GroupSystem n} {w₀ : Targets} {d Z : ℝ} {Λ : Finset ℝ}
      {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n},
      Stopped F w A d Z Λ w₀ hn hc x →
      Graph.Start F.base w w.c A.ψ (trial F.extended n) x.val →
      Graph.Terminal w d Z n → Outbound F A B := by
  obtain ⟨D,dp,raw⟩ := outreach (bulkKStar w.β) F.base.L0 1 F.base.C0 F.base.Emax F.base.hL0 zero_le_one
    (zero_lt_one.trans_le F.base.hC0) F.base.hEmax
  obtain ⟨_,_,_,_,n₁,ok⟩ := proposition_bulk_proof.{0} F.base w.β w.γ
    w.hβ w.hβγ w.hγ w.C w.hC A.A A.ap w.c w.hc
  obtain ⟨n₂,small⟩ := bulk_exists_log_pow_le_rpow (show (0:ℝ)<1/1000 by norm_num) 3 (4*D/A.A)
    (by positivity [A.ap])
  filter_upwards [eventually_ge_atTop n₁,eventually_ge_atTop n₂,eventually_ge_atTop 3] with
    n l z n3 P w₀ d Z Λ hn hc x h s term e
  have r₀ := (h.endpoint delta term).2.2
  have sys : IsPhysicalSystem F.base (trial F.extended n) x.val P.t₁ P := h.orbit
  obtain ⟨_,groups,_⟩ := ok n l _ _ _ _ sys s.state s.sep s.probe r₀.tree r₀.arms
  obtain ⟨m,hm,U,i,j,N,t,L,G,C₀,M,sim,eq,out⟩ := Pins.point_view sys groups e
  let b := Pins.scaleBudget P.N (1/1000) 1
  have bp : 0 < b := by unfold b Pins.scaleBudget; positivity [P.hN]
  have st : U.t₁ ≤ T := t.trans_le (sys.2.2.2.1.trans_le sys.2.1)
  have u := raw m hm U L G C₀ M i j sim T A.Tbar A.A b F.base.hT st A.tp A.ap bp
  rw [← eq,← out,N] at u
  have pb := Pins.point_bound (d:=1/1000) (C:=D) P.hN one_pos A.ap
    (by rw [sys.2.2.2.2.1]; exact small n z)
  have law := omega_law e sys.2.2.1 F.base.hT A.tp A.ap
    (by rw [sys.2.2.2.2.1]; exact_mod_cast n3)
  let : IsFiniteMeasure (e.omega T A.Tbar A.A) := law.finite
  have pn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have lb : b ≤ here n^2 := by
    unfold b Pins.scaleBudget here
    rw [Real.one_rpow,mul_one,sys.2.2.2.2.1,←Real.rpow_mul_natCast (zero_le_one.trans pn)]
    exact Real.rpow_le_rpow_of_exponent_le pn (by norm_num)
  refine lt_of_le_of_lt ((measureReal_mono (fun v h => lt_of_le_of_lt lb h)).trans
    (u.trans pb)) ?_
  linarith [Real.rpow_pos_of_pos P.hN (-(1/1000:ℝ))]

include tr in
lemma second_time (out₁ : Outbound F A B) (ht : s ∈ Icc (-A.Tbar) T)
    (hit : B.N^(-(1/1000:ℝ)) ≤ Rt e T A.Tbar A.A B.t₁) :
    ∃ t ∈ Icc (-B.pulseInitialWindow e.left e.right A.Tbar) B.t₁,
      VelocityTest.lag n < |t-s| ∧ Pins.scaleAt e t ≤ here n ^2 := by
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
    exact hit.trans (csInf_le b ⟨s,ht,by rw [tr.setup.size]; rfl⟩)
  by_contra! no
  have eq : μ.real E = μ.real (E ∩ Icc (-B.pulseInitialWindow e.left e.right A.Tbar) B.t₁) := by
    apply measureReal_congr
    filter_upwards [on_interval law] with x u
    exact (and_iff_left u).symm
  exact (out₁ e).not_ge ((h.trans_eq eq).trans (measureReal_mono (fun t h => no t h.2 h.1)))

end
end CoulombR12.Repeated
