import CoulombR12.Prescribed.Recipe

/-! Exact connected component of the one-dimensional Kepler lower test. The force is zero outside it, including at every negative time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RetainedForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

/-- The representatives p and q are fixed before forming the force. -/
def safe (K : KeplerSolution) (s c p q : ℝ) :=
  {t ∈ Icc 0 K.T | c*(p+q*|t-s|) ≤ ‖K.z t‖}

def keep (K : KeplerSolution) (s c p q : ℝ) :=
  connectedComponentIn (safe K s c p q) s

lemma safe_closed (K : KeplerSolution) (s c p q : ℝ) :
    IsClosed (safe K s c p q) :=
  isClosed_Icc.isClosed_le (by fun_prop) K.hz_cont.norm

lemma kept (h : t ∈ keep K s c p q) :
    t ∈ Icc 0 K.T ∧ c*(p+q*|t-s|) ≤ ‖K.z t‖ :=
  connectedComponentIn_subset _ _ h

lemma seg : t ∈ keep K s c p q ↔ uIcc s t ⊆ safe K s c p q := by
  constructor
  · intro h
    have k : s ∈ safe K s c p q := connectedComponentIn_nonempty_iff.mp ⟨t,h⟩
    exact (isPreconnected_connectedComponentIn.ordConnected.uIcc_subset
      (mem_connectedComponentIn k) h).trans (connectedComponentIn_subset _ _)
  intro h
  exact isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc h right_mem_uIcc

lemma closed (K : KeplerSolution) (s c p q : ℝ) :
    IsClosed (keep K s c p q) := by
  by_cases h : s ∈ safe K s c p q
  · let I := keep K s c p q
    have m : s ∈ I := mem_connectedComponentIn h
    have sub : closure I ⊆ safe K s c p q :=
      closure_minimal (connectedComponentIn_subset _ _) (safe_closed ..)
    exact isClosed_of_closure_subset
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure m) sub)
  rw [keep,connectedComponentIn_eq_empty h]
  exact isClosed_empty

def force (K : KeplerSolution) (s c p q : ℝ) :=
  (keep K s c p q).indicator (fun u => K.N⁻¹ • coulombK (K.z u))

lemma int (K : KeplerSolution) (s c p q : ℝ) :
    IntegrableOn (force K s c p q) (Icc 0 K.T) :=
  ((K.coulombK_z_cont.const_smul K.N⁻¹).integrableOn_compact isCompact_Icc).indicator
    (closed ..).measurableSet

lemma off (h : t ∉ Icc 0 K.T) : force K s c p q t = 0 :=
  indicator_of_notMem (fun m => h (kept m).1) _

lemma at_date (h : t ∈ keep K s c p q) :
    force K s c p q t = K.N⁻¹ • coulombK (K.z t) :=
  indicator_of_mem h _

end
end CoulombR12.RetainedForce
