import CoulombR12.SingleAnchor.Ordered
import CoulombR12.IntervalCost.Apply

/-! Use the bulk estimate at the scale of the incident edges, allowing the anchor and its exterior to vary. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingleAnchor
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Restoration (dx dv err edgeX dy dw distE single kick edge_eq swap one_cont kick_le kick_cont
  vc xc move move_pair Stays arc_response multiplier apart inflate R Rp width width_nn)
open Passages Passages.Angles
open Centres (rgt)
open Restore
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {B : VlasovBackground}
    {a M d Z D Y C v σ R L M₁ : ℝ} {k b : ℕ} {w : Coordinates.Range}
    {i₀ j₀ l : Fin n} {s t₀ u : ℝ} {e : Sym2 (Fin n)}
    {cal : Calibration B}

open Coordinates.Range (Scene Order Branch)
open Restoration (phase_nn fraction)
variable {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n} {V : Set H.verts}
    {x y z : H.verts} {c : Scene H} {ε K η β χ : ℝ}
    (g : Duo w cal A Λ M K d D Z η k b c T V)
    (large : 3 ≤ width D n)
    (h : x ∈ ({y,z} : Set H.verts))
    (p : Scales.Tiny w ε) (tiny : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1)
    (hm : 1 ≤ M) (sm : Small w cal M D Z k b n)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related)
open Volume (paired tagged Realizes)
open Reduction.Blocks (embedEdge)
open FirstEquality (power)
attribute [local instance high] Replay.liveEq
variable {F : FlowData a σ} {cal₀ : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L₁ : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    (r₀ : Measured.Ready F w cal₀ A Λ d M ε D Z v 2 k b n J₁)
    (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode o v₁ 0 a₀.F a₀.S P)
    (r₂ : Realizes F w cal₀ A Λ β d M ε D Z k b a₀.i a₀.q a₀.mode o v₂ 0 a₀.F a₀.S Q)
    (a₁ : Related a₀.turn a₀.origin ∅ v₁
      (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S) (boxScaleP0 n v) P y₁)
    (a₂ : Related a₀.turn a₀.origin ∅ v₂
      (scene a₀.q a₀.i v₂ 0 a₀.F a₀.S) (boxScaleP0 n v) Q y₂)

structure Limit (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (d M ε D Z v χ : ℝ) (n : ℕ) : Prop where
  base : Cuts.exponent A ≤ χ
  vp : 0 ≤ v
  small : 3*v ≤ χ
  large : 3 ≤ width D n
  ready : AllReady F w cal₀ A Λ d M ε D Z χ n

lemma limits (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (d M ε Z : ℝ)
    (dp : 0 < D) (ge : w.γ < χ) (step : w.δ' ≤ w.p.deltaStar)
    (base : Cuts.exponent A ≤ χ) (vp : 0 ≤ v) (small : 3*v ≤ χ) :
    ∀ᶠ n : ℕ in atTop, Graph.Terminal w D Z n → Limit F w cal₀ A Λ d M ε D Z v χ n := by
  filter_upwards [Restore.ready F w cal₀ A Λ d M ε D Z ge step,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (3/(100*D))]
    with n r z h
  exact ⟨base,vp,small,(div_le_iff₀' (by positivity : 0 < 100*D)).mp z,r h⟩

variable (lim : Limit F w cal₀ A Λ d M ε D Z v χ n)

include lim r₀ in
lemma stronger :
    Uniform r₀.scales F cal₀ A Λ M (Outer.constant cal₀ A M) d D Z χ k n :=
  let f := r₀.regular
  ⟨f.reg,f.data,f.large.trans lim.base,f.small.trans_le lim.base,lim.ready,f.cost,f.thresh⟩

lemma room_pin (nn : 1 ≤ (n:ℝ)) (v₀ : 3*v ≤ χ) :
    boxScaleP0 n v ≤ Restoration.R χ n := by
  rw [boxScaleP0,←Real.rpow_add (zero_lt_one.trans_le nn)]
  exact Real.rpow_le_rpow_of_exponent_le nn (add_le_add le_rfl v₀)

lemma balls (nn : 1 ≤ (n:ℝ)) (v₀ : 3*v ≤ χ)
    (l : z₁ ∈ closedBall (history P 0 x) (boxScaleP0 n v))
    (r : z₁ ∈ closedBall (history Q 0 x) (boxScaleP0 n v)) :
    err P Q x 0 ≤ 4*Restoration.R χ n := by
  have u := (dist_triangle_left (history P 0 x) (history Q 0 x) z₁).trans
    (add_le_add (mem_closedBall.mp l) (mem_closedBall.mp r))
  rw [dist_eq_norm,Prod.norm_def] at u
  have a := room_pin nn v₀
  rw [err]
  exact (add_le_add (max_le_iff.mp u).1 (max_le_iff.mp u).2).trans (by linarith only [a])

end
end CoulombR12.SingleAnchor
