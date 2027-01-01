import CoulombR12.Probe.Common
import CoulombR12.Jump.Cases

/-! A test on the actual parent and a target continued from the observed prefix. The true paths and the prefix may vary with each candidate launch. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Probe
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
variable {α : Type*} {Z : ℝ → R3} {K K' : Set PhasePoint}
    {n : ℕ} {L B p₀ p₁ p₂ ρ ε : ℝ} {E : Set Launch} {l : Launch}

structure Gate (P : Density T) where
  inner : Set PhasePoint
  middle : Set PhasePoint
  L : ℝ
  lag : ℝ
  speed : ℝ
  count : ℕ
  testRadius : ℝ
  radius : ℝ
  drift : ℝ
  level : ℝ
  range : LaunchTest.Range inner L
  dn : 0 ≤ speed
  an : 0 ≤ level
  rn : 0 ≤ drift
  pn : 0 ≤ radius
  local_lag : lag ≤ Local.localTime P.M
  gap : LaunchTest.buffer inner middle (growth P*drift)
  room : growth P*drift + radius ≤ testRadius

def origin (X : ℝ → PhasePoint) (x : R3) (a : ℝ) (v : R3) : PhasePoint := Fork.base X x a + ((0,v):PhasePoint)

def launchCurve (X : ℝ → PhasePoint) (x : R3) (m : Continuous X) : Curve :=
  ⟨fun t => (X t).1 + x,m.fst.add continuous_const⟩

namespace Gate
variable (G : Gate P)

def actual (s : ℝ) (U : Curve) :=
  LaunchTest.test P G.middle G.L G.lag G.speed G.count G.testRadius U s ≤ G.level

structure Prefix (X : ℝ → PhasePoint) (x : R3) (Z : ℝ → R3) (s : ℝ) : Prop where
  member : s ∈ Icc 0 T
  launch : ∃ U : Curve, (∀ t ∈ Icc 0 s, dist ((X t).1+x) (U t) ≤ G.drift) ∧ G.actual s U
  target : ∃ U ∈ good P G.speed G.radius G.count, U ∈ tracks Z G.drift s

def endTime (X : ℝ → PhasePoint) (x : R3) (m : Continuous X) :=
  LaunchTest.last P G.inner G.L G.lag G.speed G.count G.radius (launchCurve X x m) G.level

theorem before (m : Continuous X) (v : G.Prefix X x Z s) : s ≤ G.endTime X x m := by
  obtain ⟨U,d,h⟩ := v.launch
  have u := LaunchTest.test_transfer (P:=P) (X:=launchCurve X x m) (Y:=U) (L:=G.L) (d:=G.lag) (n:=G.count) d G.gap G.room G.dn G.rn G.pn
  exact LaunchTest.le_last (P:=P) (n:=G.count) (L:=G.L) (K:=G.inner) (X:=launchCurve X x m) (p:=G.radius) (D:=G.speed) (d:=G.lag) (A:=G.level) ⟨v.member,u.trans h⟩

def fixedHit (X : ℝ → PhasePoint) (x : R3) (Z : ℝ → R3) (p : ℝ) :=
  {l : Launch | ∃ s, G.Prefix X x Z s ∧ l.1 ∈ Icc 0 s ∧
    Jump.direct P Z G.inner l.1 G.lag p s (origin X x l.1 l.2)}

def splitCost (T r A : ℝ) :=
  volume (Icc 0 T) * ENNReal.ofReal (257 * unitBallVolumeR3 * r^2) +
    ENNReal.ofReal r⁻¹ * ENNReal.ofReal A

end Gate


end
end CoulombR12.Probe
