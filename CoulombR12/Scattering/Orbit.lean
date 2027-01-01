import CoulombR12.KeplerVolume.Liouville
import CoulombR3.Section2.KeplerExistence

/-! Repulsive Kepler motion through any nonzero pin on the full time axis. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.Scattering
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open KeplerVolume (state run tendsto_run)
variable {K : KeplerSolution} {N h a b s t u Q H c C p R T : ℝ}
    {x v W : R3} {z : PhasePoint}

/-- The orbit agrees with every solution on every finite observation
window. Time here is measured relative to the pin. -/
def travel (N : ℝ) (z : PhasePoint) (t : ℝ) :=
  limUnder atTop (fun m => run N t m z)

theorem step (K : KeplerSolution) (ha : a ∈ Icc 0 K.T) (hb : b ∈ Icc 0 K.T) :
    travel K.N (state K a) (b-a) = state K b :=
  (tendsto_run K ha hb).limUnder_eq

def flip (z : PhasePoint) : PhasePoint := (z.1,-z.2)

@[simp] lemma twice (z : PhasePoint) : flip (flip z) = z := by simp [flip]

theorem backwards (K : KeplerSolution) (ha : a ∈ Icc 0 K.T) (hb : b ∈ Icc 0 K.T) :
    travel K.N (flip (state K a)) (a-b) = flip (state K b) := by
  have r (t : ℝ) (ht : t ∈ Icc 0 K.T) : K.T-t ∈ Icc 0 K.reverse.T :=
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have h := step K.reverse (r a ha) (r b hb)
  have y (t : ℝ) : state K.reverse (K.T-t) = flip (state K t) := by
    change (K.z (K.T-(K.T-t)),-K.v (K.T-(K.T-t))) = _
    rw [sub_sub_cancel];rfl
  rwa [y,y,show K.T-b-(K.T-a) = a-b by ring] at h

theorem window (hn : 0 < N) (hz : z.1 ≠ 0) (ha : a ≤ 0) (hb : 0 ≤ b) :
    ∃ K : KeplerSolution, K.N = N ∧ K.T = b-a ∧ state K (-a) = z ∧
      ∀ t ∈ Icc a b, travel N z t = state K (t-a) := by
  obtain ⟨K,ht,hN,hx,hv⟩ := KeplerSolution.exists_from_pin hn
    (show -a ∈ Icc 0 (b-a) from ⟨neg_nonneg.mpr ha,by linarith⟩) hz z.2
  have y : state K (-a) = z := Prod.ext hx hv
  refine ⟨K,hN,ht,y,?_⟩
  rintro t ⟨at₀,tb⟩
  have m : -a ∈ Icc 0 K.T := ht.symm ▸ ⟨neg_nonneg.mpr ha,by linarith⟩
  have d : t-a ∈ Icc 0 K.T := ht.symm ▸ ⟨sub_nonneg.mpr at₀,by linarith⟩
  simpa only [y,hN,sub_neg_eq_add,sub_add_cancel] using step K m d

theorem horizon (hn : 0 < N) (hz : z.1 ≠ 0) (ht : 0 ≤ T) :
    ∃ K : KeplerSolution, K.N = N ∧ K.T = T ∧ state K 0 = z ∧
      ∀ t ∈ Icc 0 T, travel N z t = state K t := by
  simpa only [neg_zero,sub_zero] using window hn hz le_rfl ht

end
end CoulombR12.Scattering
