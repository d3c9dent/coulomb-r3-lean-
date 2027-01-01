import CoulombR12.CoreEstimate.Input

/-! The physical relative orbit supplies initial conditions for the Kepler flow. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CoreEstimate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}

variable (d : Input cal f β C₇ s H G)

structure ActualPair (B : VlasovBackground) (e : LocalEdge P) (G : ℝ) (Y : IsolatedPair) : Prop where
  stop : Y.s = P.t₁
  count : Y.N = P.N
  slope : Y.D₀ = B.L0
  pos : ∀ u, Y.y u = P.x e.left u - P.x e.right u
  vel : ∀ u, Y.v u = P.vRel e.left e.right u
  ext : ∀ t ∈ Icc 0 Y.s, ‖Y.g t‖ ≤ G

lemma extract (ph : Actual B P) (sig : signal B e P.t₁ ≤ G) (gp : 0 ≤ G) :
    ∃ Y, ActualPair B e G Y := by
  obtain ⟨_,_,_,_,t,sys⟩ := ph.sys
  have a := sys.2.2.2.1
  have u (r) (m : r ∈ Icc 0 t) : ‖localPairCorrection B P e.left e.right r‖ ≤ G :=
    (Individual.difference sys e (a.symm ▸ m)).trans sig
  let Y := physicalIsolatedPair sys e zero_lt_one gp (by simpa using u)
  exact ⟨Y,a.symm,rfl,rfl,fun _ => rfl,fun _ => rfl,u⟩

variable {Y : IsolatedPair}
lemma ActualPair.radius (l : ActualPair B e G Y) (u : ℝ) : Y.r u = P.r e.left e.right u := by
  rw [IsolatedPair.r,l.pos];rfl

structure Motion (B : VlasovBackground) (cal : Calibration B)
    (f : Profile P e.left e.right) (s β : ℝ) (K : KeplerSolution) : Prop where
  total : K.T = B.T
  count : K.N = P.N
  anchor : K.z s = P.x e.left s - P.x e.right s
  speed : K.v s = P.vRel e.left e.right s
  limit : ∀ t ∈ Icc 0 B.T, ‖K.v t‖ ≤ speedCost cal β * f.Q

include d in
lemma Input.motion (l : ActualPair B e G Y) : ∃ K, Motion B cal f s β K := by
  have h : Y.s ≤ B.T := l.stop.trans_le d.actual.stop
  have hs : s ∈ Icc 0 Y.s := l.stop.symm ▸ d.date
  have raw : Y.rawPhaseScale s ≤ range B β := by
    rw [IsolatedPair.rawPhaseScale,l.radius,l.vel,l.count]
    exact d.scale
  have close : Y.r s ≤ f.Q/(2*f.Cq) := by rw [l.radius,d.ratio];exact d.narrow
  obtain ⟨K,t,n,p,v,_,a,_⟩ := f.exists_kepler_at_pin Y h hs l.stop l.count
    (l.radius s) (l.vel s) (range_one B β) raw close
  rw [d.ratio] at a
  exact ⟨K,t,n.trans l.count,p.trans (l.pos _),v.trans (l.vel _),a⟩

end
end CoulombR12.CoreEstimate
