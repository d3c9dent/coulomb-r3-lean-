import CoulombR12.PhysicalClamp.Unique

/-! The clamped path and the Kepler path in integral form on every interval through the pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PhysicalClamp
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

open ClampedField
variable (R : Scale) (h : R.small ≤ 1/4)
    {y v : R3} {σ : ℝ}

def pos (K : KeplerSolution) (s t : ℝ) :=
  R.solution K.hT (K.z s) h s t (K.v s)

def vel (K : KeplerSolution) (s t : ℝ) :=
  R.speed K.hT (K.z s) h s t (K.v s)

def field (K : KeplerSolution) (s t : ℝ) :=
  R.aroundPin K.hT (K.z s) h s t (K.v s)

lemma cv (K : KeplerSolution) (s : ℝ) : Continuous (vel R h K s) :=
  R.speed_cont K.hT _ h s _

lemma cx (K : KeplerSolution) (s : ℝ) : Continuous (pos R h K s) :=
  continuous_iff_continuousAt.mpr fun t =>
    ((Scale.primitive (cv R h K s) s t).const_add (K.z s)).continuousAt

lemma ca (K : KeplerSolution) (s : ℝ) : Continuous (field R h K s) :=
  R.around_cont K.hT _ h s _

def diff (K : KeplerSolution) (s t : ℝ) :=
  (2:ℝ) • field R h K s t - (2/K.N) • coulombK (K.z t)

lemma cd (K : KeplerSolution) (s : ℝ) : ContinuousOn (diff R h K s) (Icc 0 K.T) :=
  ((ca R h K s).const_smul (2:ℝ)).continuousOn.sub
    (K.coulombK_z_cont.const_smul (2/K.N))

lemma position (hs : s ∈ Icc 0 K.T) (ht : t ∈ Icc 0 K.T) :
    pos R h K s t - K.z t = ∫ r in s..t, vel R h K s r - K.v r := by
  rw [intervalIntegral.integral_sub ((cv R h K s).intervalIntegrable _ _)
    (K.hv_cont.mono (uIcc_subset_Icc hs ht)).intervalIntegrable,←K.hz_int s hs t ht]
  change K.z s + (∫ r in s..t, vel R h K s r) - K.z t = _
  abel

lemma velocity (hs : s ∈ Icc 0 K.T) (ht : t ∈ Icc 0 K.T) :
    vel R h K s t - K.v t = ∫ r in s..t, diff R h K s r := by
  unfold diff
  have i : IntervalIntegrable (fun r => (2:ℝ) • field R h K s r) volume s t :=
    ((ca R h K s).const_smul (2:ℝ)).intervalIntegrable _ _
  have j : IntervalIntegrable (fun r => (2/K.N) • coulombK (K.z r)) volume s t :=
    ((K.coulombK_z_cont.const_smul (2/K.N)).mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  rw [intervalIntegral.integral_sub i j,
    intervalIntegral.integral_smul,←K.hv_int s hs t ht]
  change K.v s + (2:ℝ) • (∫ r in s..t, field R h K s r) - K.v t = _
  abel

end
end CoulombR12.PhysicalClamp
