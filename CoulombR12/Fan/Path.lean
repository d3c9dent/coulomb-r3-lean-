import CoulombR12.Fan.Relations

/-! The path estimate for fixed endpoints and a fixed list of distinct internal labels. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

variable {ψ : ℝ}

def path (F : FlowData a T) (J : Set PhasePoint) (s ψ : ℝ) (n : ℕ)
    (X Z : ℝ → PhasePoint) (k : ℕ) :=
  word (leaf F.extended J s n X) (link F J s ψ n) (leaf F.extended J s n Z) k

namespace Input
variable (g : Input F J R d ψ n)
include g

lemma path_meas (e : Endpoints F J s R d n X Z) (k : ℕ) :
    MeasurableSet (path F J s ψ n X Z k) :=
  word_meas (leaf_meas (B:=F.extended) g.meas e.time e.left _) (g.links e).free_meas (g.links e).end_meas k

lemma improved (e : Endpoints F J s R d n X Z)
    (z : PhasePoint) (m : z ∉ longStay F.extended s n R X) :
    (Initial.law F.extended).real {y | y ∈ leaf F.extended J s n X ∧ (y,z) ∈ link F J s ψ n} ≤
      7*smallCost n := by
  rw [show 7*smallCost n = smallCost n + 6*smallCost n by ring]
  apply separately (g.mark z)
  intro E a i
  rcases E.eq_empty_or_nonempty with h|⟨y,hy⟩
  · rw [h,measureReal_empty]
    positivity [small_pos g.pos]
  obtain ⟨j,u,_⟩ := (a hy).2
  have q := movable (B:=F.extended) e.time (scale_pos g.pos) g.bound u
  apply g.twin e.time e.left q (e.to_free z j) (short_stay m u)
  intro v hv
  obtain ⟨⟨l,f⟩,_,_,h⟩ := a hv
  exact ⟨l,f,(h.resolve_right (i v hv)).2⟩

theorem probability (e : Endpoints F J s R d n X Z)
    (k : ℕ) (single : k = 0 → volume.real (together s (scope n R) X Z) ≤ allowance n) :
    (distn (Initial.law F.extended) (k+1)).real (path F J s ψ n X Z k) ≤
      8*smallCost n*largeCost n^k := by
  have i : s ∈ Icc 0 F.extended.T := e.time
  have l := leaf_meas g.meas i e.left (n:ℝ)
  cases k with
  | zero =>
    apply (g.links e).single l
    refine (g.twin e.time e.left e.right e.to_right (single rfl) ?_).trans ?_
    · exact fun _ y => ⟨y.1.1,y.1.2,y.2.2⟩
    · rw [pow_zero,mul_one]
      linarith [small_pos g.pos]
  | succ k =>
    exact (g.links e).many l (stay_meas F.extended s n R e.left.meas) (small_pos g.pos).le
      (g.fee e.time.2 e.left) (thin g.toPrices g.rn i.2 e.left.meas) (g.improved e) k

end Input

end
end CoulombR12.Fan
