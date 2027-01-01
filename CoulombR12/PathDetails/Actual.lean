import CoulombR12.PathDetails.Disjoint
import CoulombR12.Fan.Union

/-! The manuscript tuple count and union bound for the actual path tests, on the original product law. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Fan
variable {N K c s p Q τ a b L R C A B D d x y z : ℝ}
set_option synthInstance.maxSize 8192

open Returns
open scoped Initial
open CoulombR3.Section2.Background Exceptional

variable {T : ℝ} {n : ℕ}

def orderedCount (F : FlowData a T) (J : Set PhasePoint) (R d ψ : ℝ)
    (m : ℕ) (e : FanEndpointPair) (y : Sample n) :=
  let L (a : FanCandidate n) := a.walk.sampleLabels
  ∑ t : Fin m → FanCandidate n,
    (if Pairwise (fun i j => Disjoint (L (t i)) (L (t j))) then
      ⋂ i, (fun y : Sample n => fun j : L (t i) => y j.1) ⁻¹' Fan.test F J R d ψ e (t i).walk
      else (∅ : Set (Sample n))).indicator (fun _ => (1:ℝ)) y

theorem actual_tuples (F : FlowData a T) (R d ψ C : ℝ) (M : ℕ) (hm : 6*(C+2)/η < M) :
    ∀ᶠ n in atTop, ∀ {J}, Input F J R d ψ n →
    ∀ (m : ℕ) (entry : Fin m → FanEndpointPair), (m:ℝ) ≤ (n:ℝ)^C →
      (∀ i, ∫ y, orderedCount F J R d ψ M (entry i) y ∂samples F.extended (Fin n) ≤
        (n:ℝ)^(-(M:ℝ)*η/6)) ∧
      ∃ E : Set (Sample n), MeasurableSet E ∧
        (samples F.extended (Fin n)).real E ≤ (n:ℝ) ^ C * (n:ℝ)^(-(M:ℝ)*η/6) ∧
        (n:ℝ) ^ C * (n:ℝ)^(-(M:ℝ)*η/6) ≤ (n:ℝ)^(-(2:ℝ)) ∧
        ∀ y ∉ E, ∀ i, ∀ w : Fin M → FanWalk n, Fan.disjoint w →
          ¬ ∀ j, matchesTest F J R d ψ (entry i) y (w j) := by
  filter_upwards [Fan.count] with n h J g m entry size
  let S := trial F.extended n
  let L (a : FanCandidate n) := a.walk.sampleLabels
  let U (i : Fin m) (a : FanCandidate n) : Set (L a → PhasePoint) :=
    Fan.test F J R d ψ (entry i) a.walk
  have p (i) := h (fun a => (samples F.extended (Fin n)).real
    ((fun y (j : L a) => y j.1) ⁻¹' U i a)) (fun a => g.ordered (entry i) a.walk)
  have l : (Fintype.card (Fin m):ℝ) ≤ (n:ℝ)^(C:ℝ) := by simpa only [Fintype.card_fin] using size
  have := S.hP
  have o := disjoint_tuples C M hm g.base l S.hZ_iIndep S.hZ_meas L U
    (fun i a => g.read (entry i) a.walk)
    (fun i => (p i).trans (Real.rpow_le_rpow_of_exponent_le g.base (by linarith [η_pos])))
  refine ⟨o.2.1,_,o.1,o.2.2.1,o.2.2.2,?_⟩
  intro y hy i w hw a
  let t j := FanCandidate.ofWalk (w j)
  apply hy
  refine ⟨i,t,fun j k v => disjoint_labels (hw j k v),?_⟩
  intro j
  have e : (w j).code = (t j).walk.code := (FanCandidate.walk_code (t j)).symm
  exact (matches_iff y).mpr ((Fan.transfer y e).mp (a j))

end
end CoulombR12.PathDetails
