import CoulombR12.IntervalTail.Speed
import CoulombR12.IntervalTail.Local

/-! Pay the separated isolated contribution by the tail outside its wider peak band. -/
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


variable (cost : Costs cal A p B.N) (big : ¬Moments.Minor w A f)
    (off : ¬Marks.marked F.base A.ψ f) (adj : e.Adj f) (read : Dates.Reading F.base A w f J d M t)
    (u : d ≤ p.nu) (sp : p.a = w.p.a)

include reg tr cost hit adj big off read u sp in
lemma isolated (iso : Isolated F.base f A.ε) (away : distant p B.N s₁ s₂ t) :
    (f.dStar A.Tbar).real (slice s₁ s₂) ≤ span B.N p * Marks.weight f T A.Tbar A.A := by
  have low := height reg cost iso big
  have lo := (exp_bound w.p).2
  have cen : Dates.centred F.base A f :=
    ⟨iso,low,(Real.rpow_le_rpow_of_exponent_le reg.jump.one
      (by linarith [w.p.hnu_pos] : -(1/10:ℝ) ≤ -w.p.a)).trans
      ((positive_mass tr cost big sp).trans (weight_total tr f))⟩
  have z := Dates.peak_off (d:=A.ψ/400) (reg.cert _ iso) reg.jump.one A.pp cost.psi low
    (reg.facts f off iso).cap (by linarith [A.pp])
  obtain ⟨K,fees⟩ := cost.fee
  have y := (Dates.Peak.tails reg.setup fees z A).1
  have w₁ := width_f reg hit cost big off adj iso
  have wh : ∀ r ≤ A.ψ/400, B.N^r * duration f ≤ span B.N p := by
    intro r h
    refine (mul_le_mul_of_nonneg_left w₁ (Real.rpow_nonneg B.hN.le _)).trans ?_
    rw [←Real.rpow_add B.hN]
    exact Real.rpow_le_rpow_of_exponent_le reg.jump.one (by linarith [cost.narrow,cost.psi])
  have a₁ : |t-centre f| ≤ span B.N p :=
    le_trans (read.usual cen) (wh d (by linarith [cost.narrow,A.pp]))
  have sub : slice s₁ s₂ ⊆ (Dates.band f (B.N^(A.ψ/400)))ᶜ := by
    intro x hx h
    have a₂ : |x-centre f| ≤ span B.N p := le_trans h (wh _ le_rfl)
    rw [abs_le] at a₁ a₂
    exact (away x hx).not_ge (abs_le.mpr (by constructor <;> linarith))
  let := (reg.setup.omega F.base A f).finite
  have z₁ := (measureReal_mono (μ:=Dates.physical F.base A f) sub).trans y
  have q := Relocate.D_bound reg.toSchedule f (slice s₁ s₂)
  rw [←reg.size] at q
  refine q.trans ((mul_le_mul cost.logs z₁ measureReal_nonneg
    (Real.rpow_nonneg B.hN.le _)).trans ?_)
  rw [←mul_div_assoc,←mul_assoc,←Real.rpow_add B.hN]
  have exp : B.N^(p.chi + -(A.ψ/400)) ≤ span B.N p := by
    apply Real.rpow_le_rpow_of_exponent_le reg.jump.one
    unfold LocalTestParams.chi
    linarith [cost.narrow,A.pp]
  apply le_trans _ (mul_le_mul_of_nonneg_right exp (show 0 ≤ Marks.weight f T A.Tbar A.A from
    measureReal_nonneg))
  exact div_le_self (mul_nonneg (Real.rpow_nonneg B.hN.le _) measureReal_nonneg) (by norm_num)

end
end CoulombR12.IntervalTail
