import CoulombR12.RepeatCost.Theorem
import CoulombR3.Section3.WindowCharge

/-! Localize a physical interval occurrence at the pulse centre without changing the stopping time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalEvent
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

def slice (s₁ s₂ : ℝ) := Icc s₁ s₂ ∩ Ioi 0
def installment (A : Graph.Settings) (p : LocalTestParams) (s₁ s₂ : ℝ) (f : LocalEdge B) :=
  2 * (n:ℝ)^(10*p.chi) * (f.dStar A.Tbar).real (slice s₁ s₂)

structure Hit (F : FlowData a T) (A : Graph.Settings) (p : LocalTestParams) (s₁ s₂ : ℝ)
    (e : LocalEdge B) : Prop where
  iso : Isolated F.base e A.ε
  fast : B.N^(-(1/3:ℝ)+p.nu) ≤ e.initialScale
  high : (n:ℝ)^(1-4*p.chi) * e.initialScale^2 ≤ Marks.weight e T A.Tbar A.A
  big : (n:ℝ)^(3/10:ℝ) ≤ Marks.weight e T A.Tbar A.A
  low : ∀ f, e.Adj f → Marks.weight f T A.Tbar A.A ≤ (n:ℝ)^p.lamStar
  width : duration e ≤ (n:ℝ)^(-3*p.nu+3*p.chi)
  near : ∀ t ∈ Icc s₁ s₂, |t - centre e| ≤ 2*(n:ℝ)^(-p.nu)
  paid : (n:ℝ)^(-10*p.chi) ≤ ∑ f ∈ e.neighbors, (f.dStar A.Tbar).real (slice s₁ s₂)

include tr in
lemma heavy_of_window (fast : B.N^(-(1/3:ℝ)+p.nu) ≤ e.initialScale)
    (w : (n:ℝ)^(1-4*p.chi) * e.initialScale^2 ≤ Marks.weight e T A.Tbar A.A) :
    (n:ℝ)^(3/10:ℝ) ≤ Marks.weight e T A.Tbar A.A := by
  rw [tr.setup.size] at fast
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) fast 2)
    (by positivity)).trans w)
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _),←Real.rpow_add (zero_lt_one.trans_le (by exact_mod_cast (by omega : 1 ≤ n) : 1 ≤ (n:ℝ)))]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n) : 1 ≤ (n:ℝ))
  norm_num [LocalTestParams.chi]
  linarith [p.hnu_pos]

include tr in
lemma neighbors_low (tests : NoStrictPhysicalLocalTests B p T A.Tbar A.A)
    (fast : B.N^(-(1/3:ℝ)+p.nu) ≤ e.initialScale)
    (m : (n:ℝ)^(1-4*p.chi) * e.initialScale^2 ≤ Marks.weight e T A.Tbar A.A) :
    ∀ f, e.Adj f → Marks.weight f T A.Tbar A.A ≤ (n:ℝ)^p.lamStar := by
  intro f h
  rw [←tr.setup.size]
  apply tests.deflection e f h
  rw [←tr.setup.size] at m
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow_of_exponent_lt (by linarith [tr.setup.n₃]) ?_)
    (sq_pos_of_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos B.hN _) fast))) m
  unfold LocalTestParams.chi LocalTestParams.rhoStar
  linarith [p.hlamStar_lo,p.hlam_pos,p.hnu_lt]

include tr in
lemma arise (tests : NoStrictPhysicalLocalTests B p T A.Tbar A.A)
    (ang : Angles.Conclusion F.base B A.ε A.Tbar A.A p)
    (occurs : intervalHit T A.Tbar p A.A e B.t₁) :
    ∃ s₁ s₂, Hit F A p s₁ s₂ e := by
  obtain ⟨fast,x,y,_,_,_,size,hw,ds⟩ := occurs
  have m := hw.trans (Binned.wt_le tr _ _)
  rw [Wend e _ _ _ tr.pos.le] at hw
  obtain ⟨h,wd,t,mt,mt'⟩ := ang.converse e x y fast hw
  rw [tr.setup.size] at m wd size ds
  refine ⟨x,y,h,fast,m,heavy_of_window tr fast m,neighbors_low tr tests fast m,wd,?_,?_⟩
  · change |t-centre e| ≤ B.N^(-p.nu)/10 at mt'
    rw [tr.setup.size] at mt'
    intro s ms
    rw [abs_le] at mt' ⊢
    constructor <;> linarith [ms.1,ms.2,mt.1,mt.2]
  · simp_rw [Dend _ _ tr.pos.le] at ds
    exact ds

end
end CoulombR12.IntervalEvent
