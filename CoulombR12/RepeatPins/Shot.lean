import CoulombR12.RepeatPins.Read

/-! Negative-time shear or a late admissible physical launch on the oriented last edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatPins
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
open PrefixMass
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
open TreeVolume hiding tagged
open Measured (times points)
open PinMoment (pin)
open RepeatTree (Test Alone Floor)
open Primitive (Signal Accurate)
open CommonPath (Fits)
open Unforced (grain)
open Comparison (Facts)
open Volume (tagged paired)
variable {j₀ j₁ : Ed a₀.q} {z₁ p₀ : PhasePoint} {o : Bool} {L₁ : Volume.Shell a₀.q}
    {g₁ : Ed a₀.q → RoughPin} {J₁ : Set PhasePoint}
    {x₀ y₀ z₀ : H.verts} {q₀ : RoughPin}
    (r₀ : Measured.Ready F w cal A Λ d M ε D Z v C₀ k b n J₁)
    (dat : Measured.Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L₁ (times g₁) (points g₁ z₁) B hn hc)
    (δ₀ : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n)
    (ok : MixedPins.room w cal A n)
    (low : ∀ j, -A.Tbar ≤ (g₁ j).1)
    (facts : Facts cal w A B) (acc : Accurate full F w A B)
    (ray : Rays.Ready F cal w A Λ M C n)
    (off : Interior.marks a₀ = ∅)

variable (site : Place a₀ x₀ y₀ r₁ z₀ j₀ j₁ l)
    (seen : Test F A hn hc (graphOf a₀) x₀ y₀ r₁)
    (len : a = A.Tbar)
    (vp : v ≤ 1/100)
    (dp : d ≤ 1/100)
    (read : ∀ j ∈ internal a₀, ∃ J, Dates.Reading F.base A w
      (labels hn hc (label a₀.q j)) J d M (g₁ j).1)
    (start₀ : Graph.Start F.base w w.c A.ψ (trial F.extended n) x.val)
    (out : Repeated.Outbound F A B)
    (paid : (1+2*F.base.C0+2)*grain n ≤ VelocityTest.lag n^2)

lemma scale (dp : d ≤ 1/100) : d + α₀/2 ≤ 1/10 := by
  norm_num [α₀];linarith

def endPin (a₀ : Specification.Route w H) (j₁ : Ed a₀.q) (y : H.verts) (p : RoughPin) :=
  orient a₀ j₁ y.val p

include site dat off vp in
lemma end_vel :
    dist (endPin a₀ j₁ y₀ (g₁ j₁)).2.2
      (B.v y₀ (pin (g₁ j₁).1) - B.v z₀ (pin (g₁ j₁).1)) ≤ 2*grain n := by
  have a := relative dat off vp site.last.1 (site.name.trans Sym2.eq_swap)
  rw [Prod.norm_def] at a
  rw [dist_eq_norm]
  exact (max_le_iff.mp a).2

include tr site dat off vp seen read len dp
include start₀ paid in
lemma permit : Route.Permit (VelocityTest.lag n) (endPin a₀ j₁ y₀ (g₁ j₁)) := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ht := recorded dat off seen len read site.last.1 (site.name.trans Sym2.eq_swap)
  have b : 1 ≤ 1+2*F.base.C0 := by linarith [F.base.hC0]
  have q := ForceTree.shear tr ht (scale dp) start₀ b (by linarith)
  intro s
  unfold endPin at s ⊢
  rw [orient_time] at s ⊢
  rw [min_eq_left s.le] at q
  have t : |(g₁ j₁).1| ≤ 1 := by
    have date := ht.date
    have y : -(1:ℝ) ≤ -B.pulseInitialWindow y₀ z₀ a := by
      exact neg_le_neg ((min_le_left ..).trans (F.haT.trans F.hT))
    exact abs_le.mpr ⟨y.trans date,by linarith⟩
  have y := end_vel dat off site vp
  rw [dist_eq_norm] at y
  have u := (mul_le_mul_of_nonneg_left
    ((norm_le_norm_sub_add ..).trans (add_le_add_left y _)) (abs_nonneg (g₁ j₁).1))
  refine u.trans ?_
  rw [mul_add]
  have a := mul_le_of_le_one_left (mul_nonneg (by norm_num) (Primitive.price_nn full) :
    0 ≤ 2*grain n) t
  have q' := q.trans (mul_le_mul_of_nonneg_left (RepeatHit.small_here nn)
    (zero_le_one.trans b))
  rw [add_mul _ 2 (grain n),add_comm] at paid
  exact (add_le_add a q').trans paid

include out in
lemma shot (late : VelocityTest.lag n ≤ (endPin a₀ j₁ y₀ (g₁ j₁)).1) :
    RepeatHit.Shot B x₀ y₀ z₀ (endPin a₀ j₁ y₀ (g₁ j₁)) := by
  have ht := recorded dat off seen len read site.last.1 (site.name.trans Sym2.eq_swap)
  have m := end_vel dat off site vp
  unfold endPin at late m ⊢
  rw [orient_time] at late
  have sn : 0 ≤ (g₁ j₁).1 := (Real.rpow_nonneg (by positivity : 0 ≤ (n:ℝ)) _).trans late
  have t : pin (g₁ j₁).1 = (g₁ j₁).1 := max_eq_left sn
  have g := ht.radius (scale dp) tr.pos.le
  rw [t] at m g
  unfold RepeatHit.Shot
  rw [orient_time]
  refine ⟨⟨sn,ht.last⟩,by rw [dist_eq_norm]; exact g,m,?_⟩
  exact RepeatHit.later tr out ⟨(neg_nonpos.mpr A.tp.le).trans sn,
    ht.last.trans tr.first.mem.2⟩ late (labels_spec hn hc _ (by simpa using different site.one))
      seen.2.2.2

end
end CoulombR12.RepeatPins
