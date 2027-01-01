import CoulombR12.PairIntegral.Duration

/-! The same power of N is stable under domination, addition and reversal of times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}

open LaunchPrice (pay)

structure Paid (I : Set ℝ) (N A : ℝ) (f : Pair) : Prop where
  nn : 0 ≤ A
  meas : Borel f
  price : cost I f ≤ ENNReal.ofReal (A*pay N)

variable {A B : ℝ} {f g : Pair}

lemma column (p : 0 < N) (an : 0 ≤ A) (bn : 0 ≤ B) :
    ENNReal.ofReal (A*pay N) + ENNReal.ofReal (B*pay N) = ENNReal.ofReal ((A+B)*pay N) := by
  have h := (LaunchPrice.positive p).2.2.2.2.2
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]

lemma Paid.add (h : Paid I N A f) (k : Paid I N B g) (p : 0 < N) :
    Paid I N (A+B) (fun y s t => f y s t + g y s t) := by
  refine ⟨add_nonneg h.nn k.nn,h.meas.add k.meas,?_⟩
  rw [h.meas.sum]
  exact (add_le_add h.price k.price).trans_eq (column p h.nn k.nn)

lemma Paid.rev (h : Paid I N A f) : Paid I N A (fun y s t => f y t s) :=
  ⟨h.nn,reversed_m h.meas,(flip h.meas I).le.trans h.price⟩

lemma Paid.weaken (h : Paid I N A f) (p : 0 < N) (l : A ≤ B) : Paid I N B f :=
  ⟨h.nn.trans l,h.meas,h.price.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right l (LaunchPrice.positive p).2.2.2.2.2.le))⟩

lemma Paid.smaller (h : Paid I N A f) (m : Borel g) (e : MeasurableSet I)
    (l : ∀ y s t, s ∈ I → t ∈ I → g y s t ≤ f y s t) : Paid I N A g :=
  ⟨h.nn,m,(mono e l).trans h.price⟩

end
end CoulombR12.PairIntegral
