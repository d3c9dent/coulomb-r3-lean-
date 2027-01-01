import CoulombR12.IntervalTail.Sizes

/-! Separate the contribution of a recent nonisolated neighbour using its physical time law. -/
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

def span (N : ℝ) (p : LocalTestParams) := N^(-p.nu)
def factor (A : Graph.Settings) (N : ℝ) (p : LocalTestParams) (s t : ℝ) :=
  (if |t-s| ≤ 6*span N p then A.A * Real.log N else 0) + span N p

lemma exp_bound (p : LocalTestParams) : p.nu ≤ 1/1000 ∧ 3*p.a/2+p.nu ≤ 1/1000 := by
  have x := p.hlam_lt
  norm_num at x
  rw [p.a_eq]
  constructor <;> linarith [p.hnu_lt]

include tr cost sp in
lemma logarithm : logOK w.p A.A B.N := by
  apply cost.logs.trans
  have h : 1 ≤ B.N := by linarith [tr.setup.n₃]
  apply Real.rpow_le_rpow_of_exponent_le h
  rw [←sp,p.a_eq]
  unfold LocalTestParams.chi
  linarith [p.hnu_lt,p.hlam_pos]

include tr cost sp big in
lemma positive_mass : B.N^(-w.p.a) ≤ Marks.weight f T A.Tbar A.A := by
  refine Repeated.d_total tr (p:=w.p) (logarithm tr cost sp) ?_
  rw [Dend _ _ tr.pos.le]
  exact le_of_not_gt (fun h => big (.inl h.le))

def distant (p : LocalTestParams) (N s₁ s₂ t : ℝ) :=
  ∀ y ∈ slice s₁ s₂, 2 * span N p < |t-y|

include hit in
lemma far (loc : |s-centre e| ≤ span n p) (late : ¬ |t-s| ≤ 6*span n p) :
    distant p n s₁ s₂ t := by
  intro y hy
  have b : |y-centre e| ≤ 2*span n p := hit.near y hy.1
  rw [abs_le] at loc b
  by_contra! no
  rw [abs_le] at no
  have hp : 0 ≤ span n p := by unfold span;positivity
  exact late (abs_le.mpr (by constructor <;> linarith))

include reg tr cost sp big read in
lemma unseparated (no : ¬Isolated F.base f A.ε) (away : distant p B.N s₁ s₂ t) :
    (f.dStar A.Tbar).real (slice s₁ s₂) ≤ span B.N p * Marks.weight f T A.Tbar A.A := by
  have u₀ : Dates.recent F.base A w.p f := ⟨no,lt_of_not_ge (fun h => big (.inl h))⟩
  have a := (reg.close f u₀).bound
  have b := read.recentTime u₀
  have sub : slice s₁ s₂ ⊆ (Dates.neighbourhood F.base A f)ᶜ := by
    intro y hy g
    have tiny : B.N^(-(3/100:ℝ)) ≤ span B.N p :=
      Real.rpow_le_rpow_of_exponent_le reg.jump.one (by linarith [(exp_bound p).1])
    exact (away y hy).not_ge (abs_le.mpr (by constructor <;> linarith [g.1,g.2,b.1,b.2]))
  let := (reg.setup.omega F.base A f).finite
  have z := (measureReal_mono (μ:=Dates.physical F.base A f) sub).trans a
  have y := Relocate.D_bound reg.toSchedule f (slice s₁ s₂)
  rw [←reg.size] at y
  refine y.trans ((mul_le_mul (logarithm tr cost sp) z measureReal_nonneg
    (Real.rpow_nonneg B.hN.le _)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (positive_mass tr cost big sp)
    (show 0 ≤ span B.N p from Real.rpow_nonneg B.hN.le _))
  unfold span
  rw [←Real.rpow_add B.hN,←Real.rpow_add B.hN]
  exact Real.rpow_le_rpow_of_exponent_le reg.jump.one (by rw [←sp];linarith [(exp_bound p).2])

end
end CoulombR12.IntervalTail
