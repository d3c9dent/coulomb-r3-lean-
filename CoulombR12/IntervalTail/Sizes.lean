import CoulombR12.IntervalTree.Valid

/-! Uniform costs for the edges selected by the interval test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalTail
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
open Passages.Angles (centre duration)
variable {s₁ s₂ : ℝ} {l : ℕ}
open Passages.Individual (Isolated)
open IntervalEvent (slice Hit Duo installment)
open Passages.Angles (primary impact)
variable {r₁ : ℝ} {J : Pins.Request n} (reg : Dates.Ready cal A w.p Λ d M B) (hit : Hit F A p s₁ s₂ e)


structure Costs (cal : Calibration F.base) (A : Graph.Settings) (p : LocalTestParams) (N : ℝ) : Prop where
  psi : A.ψ ≤ 1
  narrow : p.nu < A.ψ/10^8
  lower : N ^ (-p.chi) ≤ (A.A * Real.log N)⁻¹ * cal.lower
  upper : (cal.c^2)⁻¹ * cal.Cq + cal.K3 ≤ N^(A.ψ/200)
  logs : A.A * Real.log N ≤ N^p.chi
  major : Dates.cost cal A * Real.log N ≤ N^p.chi
  fee : ∃ M, Dates.Fees cal M (A.ψ/400) N

theorem costs (cal : Calibration F.base) (small : A.ψ ≤ 1) (tiny : p.nu < A.ψ/10^8) :
    ∀ᶠ N : ℝ in atTop, Costs cal A p N := by
  have c : 0 < Dates.cost cal A := by
    unfold Dates.cost Calibration.qf
    positivity [F.base.hT,cal.pos2,cal.pos3,cal.hp,zero_lt_one.trans_le cal.cq,cal.cp,A.ap]
  obtain ⟨K,h⟩ := (Dates.fees cal (show 0 < A.ψ/400 by linarith [A.pp]) (by linarith)).exists
  filter_upwards [h,cal.threshold A.ap p,
    (tendsto_rpow_atTop (show 0 < A.ψ/200 by linarith [A.pp])).eventually
      (eventually_ge_atTop ((cal.c^2)⁻¹ * cal.Cq + cal.K3)),
    eventually_log_lt_power p.chi_pos A.ap,eventually_log_lt_power p.chi_pos c]
    with N f a b u v
  exact ⟨small,tiny,a,b,u.le,v.le,K,f⟩

variable (cost : Costs cal A p B.N)

include reg cost in
lemma height (iso : Isolated F.base f A.ε) (big : ¬Moments.Minor w A f) :
    B.N^(-A.ψ/100) ≤ primary f := by
  obtain ⟨G,q,c,_,x,t,l,_,_⟩ := reg.cert f iso
  have z : G.Dscale = primary f := by rw [G.peak_eq,q];rfl
  have bd := (G.DStar_mass A.tp).2
  have k : G.K₃ = cal.K3 := (Passages.Angles.constants G t l c).2
  rw [k,c,x] at bd
  rw [←z]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos B.hN (A.ψ/200))
  rw [←Real.rpow_add B.hN,show A.ψ/200 + -A.ψ/100 = -A.ψ/200 by ring]
  have h : B.N^(-A.ψ/200) < (f.dStar A.Tbar).real univ := lt_of_not_ge (fun x => big (.inr x))
  exact (h.le.trans bd).trans (mul_le_mul_of_nonneg_right cost.upper G.Dscale_pos.le)

include tr in
lemma weight_total (f : LocalEdge B) :
    Marks.weight f T A.Tbar A.A ≤ Graph.total F.base A f B.t₁ := by
  have a := Incidence.physical tr (name f)
  rw [Binned.own,Graph.sums,VelocityTest.name,labels_inverse] at a
  exact a

end
end CoulombR12.IntervalTail
