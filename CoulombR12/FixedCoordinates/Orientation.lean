import CoulombR12.FixedCoordinates.Domain

/-! Independent reversals of the orientation of the measured differences preserve the absolute Jacobian. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.FixedCoordinates
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {q : Order H} {p : Scales.Tiny w ε}
open Response
open ExteriorResponse (SelectedPrefix Untriggered Compared)
open Centres (l rgt)
set_option maxRecDepth 4096

open scoped ContDiff
variable {V : Type} [Fintype V]

def orient (s : V → Bool) : Op (Phases V) :=
  ContinuousLinearMap.pi fun j => if s j then -(ContinuousLinearMap.proj j)
    else ContinuousLinearMap.proj j

theorem orient_apply (s : V → Bool) (x : Phases V) (j : V) :
    orient s x j = if s j then -x j else x j := by
  cases h : s j <;> simp [orient,h]

theorem twice (s : V → Bool) : Function.Involutive (orient s) := by
  intro x
  funext j
  simp only [orient_apply]
  split <;> simp

theorem abs_det (s : V → Bool) : |(orient s).det| = 1 := by
  have e : (orient s).comp (orient s) = ContinuousLinearMap.id ℝ (Phases V) :=
    ContinuousLinearMap.ext (twice s)
  have q : (orient s).det * (orient s).det = 1 := by
    rw [← Coordinates.det_comp,e]
    exact LinearMap.det_id
  have t : |(orient s).det| * |(orient s).det| = 1 := by rw [←abs_mul,q,abs_one]
  nlinarith [abs_nonneg (orient s).det]

def Nonsingular (S : Set (Phases V)) (m : Phases V → Phases V) :=
  InjOn m S ∧ ∀ x ∈ S, ContDiffAt ℝ ∞ m x ∧ 1/2 ≤ |(fderiv ℝ m x).det|

theorem oriented {L : Layout H.verts} {y : State n} {S : Set (Phases H.verts)}
    (reg : Coordinates.Range.Regular (H:=H) L y S) (s : H.verts → Bool) :
    Nonsingular S (orient s ∘ L.measure y) := by
  refine ⟨fun _ m _ m' h => reg.1 m m' ((twice s).injective h),?_⟩
  intro x m
  obtain ⟨ct,det⟩ := reg.2 x m
  have df := (ct.differentiableAt (by simp)).hasFDerivAt
  have dg := (orient s).hasFDerivAt.comp x df
  refine ⟨(orient s).contDiff.contDiffAt.comp x ct,?_⟩
  rw [dg.fderiv,Coordinates.det_comp,abs_mul,abs_det,one_mul]
  exact det

end
end CoulombR12.FixedCoordinates
