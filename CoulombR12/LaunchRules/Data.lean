import CoulombR12.LaunchRules.Target
import CoulombR12.Integrals.Parameters

/-! Use the actual parameters selected in the joint estimates. The launch parent region is exactly the monitored second layer. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LaunchRules
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)

open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open Returns (Weights Threshold growth growth_pos)
open Exceptional (domainSize domain_pos)
open Comparison (region bound monitor)
open FreeLaunch (Rules half Target FollowsPrefix)
variable {W₀ : Weights} {c : ℝ} {m : ℕ} {S : Threshold W₀ (Initial.law F.extended)}

open CoulombR3.Section2.Particles CoulombR3.Section3.Orbit
open Passages
open Integrals (Parameters)
variable {r₁ : Coordinates.Range} {u₀ : Graph.Settings} {M₀ : ℕ}
  {G : ∀ l, Set (State l)}
  (g : Parameters F S r₁ u₀ c d D m M₀ G) (cp : 1 ≤ C) (h : Fits F S C c n)

def rules : Rules F C n where
  one := h.large
  cp := cp
  d := d
  dp := g.dp
  du := g.dl
  K := region F S (c/2) n 1
  K₁ := region F S c n 1
  K₂ := region F S c n 2
  L := bound F c
  D := D
  δ := radius F n
  m := m
  dn := g.dn.le
  sn := radius_nn F n
  closed := (Comparison.range F S (half_pos g.cp.cp) n 1 (by decide)).closed
  range := Comparison.range F S g.cp.cp n 1 (by decide)
  pin := layer F S h cp
  parent := by
    rw [shift]
    have l : half n ≤ c*S.s n := h.room.trans
      (mul_le_mul_of_nonneg_right (half_le_self g.cp.cp.le) (S.pos n).le)
    exact fun _ e _ t => S.next_layer e (t.trans l)
  fit := h.fit
  space := by rw [shift,half,add_halves]

lemma occupied {y₀ : PhasePoint} (k : y₀ ∈ Initial.inner F S n)
    (e : dist y y₀ ≤ (c/2)*S.s n) :
    y ∈ (rules g cp h).K :=
  ⟨y₀,k,by simpa using e⟩

lemma target (hz : ‖z‖ ≤ bound F c) : Target (rules g cp h) z :=
  for_target g.target hz (rules g cp h).hp

lemma by_prefix (i j : Bin n C) (hs : FreeLaunch.date (a:=a) (T:=T) i s)
    (ht : FreeLaunch.date (a:=a) (T:=T) j t)
    (witness : 0 ≤ s → 0 ≤ t → d ≤ |t-s| →
      (∃ y₀ ∈ Initial.inner F S n, dist y y₀ ≤ (c/2)*S.s n) ∧
      ‖z‖ ≤ bound F c ∧ FollowsPrefix (rules g cp h) x s) :
    FreeLaunch.admitted (rules g cp h) i j x y z s t := by
  apply FreeLaunch.from_prefix _ _ _ hs ht
  intro l r f
  obtain ⟨⟨_,k,u⟩,v,w⟩ := witness l r f
  exact ⟨occupied g cp h k u,target g cp h v,w⟩

end
end CoulombR12.LaunchRules
