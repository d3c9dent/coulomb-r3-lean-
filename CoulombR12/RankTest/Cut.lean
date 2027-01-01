import CoulombR12.RankTest.Buffer

/-! Fixed locally Lipschitz cutoffs for (M) and (W), equal to one on the initial support. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RankTest
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Exceptional (dFlow blockA blockB dFlow_deriv dFlow_cont blockB_cont)
open Returns (growth)
open scoped RealInnerProductSpace Interval
variable {T a b s t r c d ε δ : ℝ} {x v w ξ η : R3} {z y : PhasePoint} {P : Density T}
attribute [local irreducible] Density.move
open Shooting Returns
open Exceptional (dPos)
variable {R p α : ℝ} {K : Set PhasePoint}

def cut (K : Set PhasePoint) (r : ℝ) (z : PhasePoint) :=
  min 1 (max 0 (2 - infDist z K * (2/r)))

lemma cut_lip (K : Set PhasePoint) (r : ℝ) : LocallyLipschitz (cut K r) := by
  have g : LocallyLipschitz (fun u : ℝ => u * (2/r)) :=
    (show ContDiff ℝ 1 (fun u : ℝ => u * (2/r)) by fun_prop).locallyLipschitz
  exact (LocallyLipschitz.const _).min ((LocallyLipschitz.const _).max
    ((LocallyLipschitz.const _).sub (g.comp (lipschitz_infDist_pt K).locallyLipschitz)))

def weights (K : Set PhasePoint) (r : ℝ) : Weights where
  θ := cut K r
  Γ := cut K r
  θ_lip := cut_lip K r
  Γ_lip := cut_lip K r
  θ_nn _ := le_min zero_le_one (le_max_left ..)
  order _ := le_rfl
  Γ_le _ := min_le_left ..

lemma cut_one (h : z ∈ K) (r : ℝ) : cut K r z = 1 := by
  unfold cut
  rw [infDist_zero_of_mem h]
  norm_num

theorem cut_tube (e : K.Nonempty) (hr : 0 < r) (h : 0 < cut K r z) :
    z ∈ tube K r := by
  have k := (lt_min_iff.mp h).2
  have l : 0 < 2-infDist z K * (2/r) := (lt_max_iff.mp k).resolve_left (lt_irrefl _)
  have j : infDist z K < r := by
    have u : infDist z K * (2/r) < 2 := by linarith
    rw [← mul_div_assoc,div_lt_iff₀ hr] at u
    linarith
  obtain ⟨y,m,i⟩ := (infDist_lt_iff e).mp j
  exact ⟨y,m,i.le⟩

lemma cut_mass (P : Density T) (ht : 0 ≤ T) (r : ℝ) :
    massCondition (weights (occupied P) r) (phaseDensity (P.f 0)) := by
  have h : ∀ᵐ z ∂phaseDensity (P.f 0), (weights (occupied P) r).θ z = 1 :=
    (ae_occupied P ht).mono fun _ u => cut_one u _
  have := P.prob
  intro A _
  have e : (fun z => ENNReal.ofReal ((weights (occupied P) r).θ z) ^ (-A)) =ᵐ[phaseDensity (P.f 0)]
      (fun _ => (1:ℝ≥0∞)) := h.mono fun z u => by simp [u]
  rw [lintegral_congr_ae e]
  simp

lemma cut_returns (P : Density T) (ht : 0 ≤ T) (hr : 0 < r)
    (h : Secants.Two P (tube (occupied P) r)) :
    returnCondition (weights (occupied P) r) P := by
  apply Secants.returns P ht h (compact_tube (compact_occupied P ht) _).isClosed
  intro z hz
  exact le_antisymm (le_of_not_gt (fun t => hz (cut_tube (nonempty P ht) hr t)))
    ((weights (occupied P) r).Γ_nn z)

end
end CoulombR12.RankTest
