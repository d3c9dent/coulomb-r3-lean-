import CoulombR3.Section3.CoordinatesInsert

/-! The scalar response bound, including all components of both position and velocity. It covers the empty label set and the interval of zero length. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.JacobianDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
variable {n : ℕ} {a : ℝ} {V : Set (Fin n)} {L : Layout V}
    {ha : 0 ≤ a} {A : Path a (Op (State n))} {g : Force a V} {P η X Y r : ℝ}

abbrev basis := EuclideanSpace.basisFun (Fin 3) ℝ

def channel (j : V) (v : Bool) (d : Fin 3) : State n →L[ℝ] ℝ :=
  (innerSL ℝ (basis d)).comp
    ((if v then ContinuousLinearMap.snd ℝ R3 R3 else ContinuousLinearMap.fst ℝ R3 R3).comp
      (ContinuousLinearMap.proj j.val))

lemma channel_le (j : V) (v : Bool) (d : Fin 3) (z : State n) :
    |channel j v d z| ≤ ‖z j‖ := by
  cases v
  · refine (abs_real_inner_le_norm (basis d) (z j).1).trans ?_
    rw [basis.orthonormal.1,one_mul]
    exact norm_fst_le _
  · refine (abs_real_inner_le_norm (basis d) (z j).2).trans ?_
    rw [basis.orthonormal.1,one_mul]
    exact norm_snd_le _

def Bounds (L : Layout V) (ha : 0 ≤ a) (A : Path a (Op (State n))) (Y : ℝ) : Prop :=
  1 ≤ Y ∧ ∀ u, L.off a u → ∀ (i : V) (k : Fin 3), ∀ t ∈ Icc 0 a,
    ∀ (j : V) v d, |channel j v d (L.column ha A u i (basis k) t)| ≤ Y

def peak (L : Layout V) (ha : 0 ≤ a) (A : Path a (Op (State n))) :=
  sInf {Y | Bounds L ha A Y}

lemma Bounds.peak_le (h : Bounds L ha A Y) : peak L ha A ≤ Y :=
  csInf_le ⟨1,fun _ hb => hb.1⟩ h

lemma of_block (h : L.Bound ha A Y) : Bounds L ha A (max 1 Y) := by
  refine ⟨le_max_left ..,fun u hu i k t ht j v d => ?_⟩
  exact (channel_le j v d _).trans ((h.2 u hu i _ (basis.orthonormal.1 k).le t ht j).trans
    (le_max_right ..))

lemma attained (ha : 0 ≤ a) (A : Path a (Op (State n))) (fit : L.Fits a) :
    Bounds L ha A (peak L ha A) := by
  have e : {Y | Bounds L ha A Y}.Nonempty := ⟨_,of_block (L.peak_bound ha A fit)⟩
  exact ⟨le_csInf e (fun _ hb => hb.1),fun u hu i k t ht j v d =>
    le_csInf e (fun _ hb => hb.2 u hu i k t ht j v d)⟩

theorem least (fit : L.Fits a) : peak L ha A ≤ Y ↔ Bounds L ha A Y := by
  refine ⟨fun z => ?_,Bounds.peak_le⟩
  have b := attained ha A fit
  exact ⟨b.1.trans z,fun u hu i k t ht j v d => (b.2 u hu i k t ht j v d).trans z⟩

end
end CoulombR12.JacobianDetails
