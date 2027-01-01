import CoulombR12.Initial.Region

/-! Transport a forecast from a completion to a fixed independent parent. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MarkPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Returns Passages
open Initial (lag lag_pos ud Parent probe)
variable {n k : ℕ} {a T P Q p r R s t u d ψ L D C : ℝ} {F : FlowData a T}
    {J K K' E : Set PhasePoint} {x y z w : PhasePoint}
attribute [local irreducible] Density.move

def enlarged (J : Set PhasePoint) (p : ℝ) := {w | ∃ x ∈ J, dist w x ≤ p}

/-- Two independent visits before perturbing either endpoint. -/
def Forecast (F : FlowData a T) (J : Set PhasePoint) (P : ℝ) (x y : PhasePoint) :=
  x ∈ J ∧ y ∈ J ∧ ∃ s ∈ Icc 0 T, ∃ t ∈ Icc 0 T,
    lag F ≤ |t-s| ∧ Chart.gap F.toDensity 0 0 (x,y) s ≤ P ∧
      Chart.gap F.toDensity 0 0 (x,y) t ≤ P

def signal (F : FlowData a T) (J : Set PhasePoint) (P : ℝ) (w z : PhasePoint) :=
  ∃ x y, Forecast F J P x y ∧ dist w x ≤ P ∧ dist z y ≤ P

def widen (F : FlowData a T) (P : ℝ) := (1+2*growth F.toDensity)*P

lemma widen_pos (F : FlowData a T) (pp : 0 < P) : 0 < widen F P := by
  unfold widen
  positivity [growth_pos F.toDensity]

lemma perturb (hs : s ∈ Icc 0 T)
    (g : Chart.gap F.toDensity 0 0 (x,y) s ≤ P)
    (l : dist w x ≤ P) (r : dist z y ≤ P) :
    Chart.gap F.toDensity 0 0 (w,z) s ≤ widen F P := by
  have e := F.toDensity.move_lipschitz F.origin hs
  have a : dist (F.toDensity.move 0 s w).1 (F.toDensity.move 0 s x).1 ≤ growth F.toDensity * P :=
    (le_max_left ..).trans ((e.dist_le_mul w x).trans (mul_le_mul_of_nonneg_left l (growth_pos _).le))
  have b : dist (F.toDensity.move 0 s y).1 (F.toDensity.move 0 s z).1 ≤ growth F.toDensity * P :=
    (le_max_left ..).trans ((e.dist_le_mul y z).trans
      (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (growth_pos _).le))
  simp only [Chart.gap,Force.zero_go] at g ⊢
  exact (dist_triangle _ _ _).trans ((add_le_add a
    ((dist_triangle _ _ _).trans (add_le_add g b))).trans_eq (by unfold widen; ring))

lemma signal_marked (h : signal F J P w z) (hu : u ∈ Icc 0 T)
    (b : dist (F.toDensity.move 0 u w) (F.toDensity.move 0 u z) ≤ Q) :
    w ∈ LaunchTest.marked F.toDensity (enlarged J P) z (lag F) (widen F P) Q := by
  obtain ⟨x,y,⟨i,j,s,hs,t,ht,g,a,c⟩,l,r⟩ := h
  exact ⟨⟨x,i,l⟩,⟨y,j,r⟩,⟨u,hu,by rwa [Force.zero_go]⟩,
    s,hs,t,ht,g,perturb hs a l r,perturb ht c l r⟩

def reserve (F : FlowData a T) (P : ℝ) :=
  P + (growth F.toDensity*(2*widen F P) + widen F P)

lemma reserve_buffer (h : J ⊆ K) (pr : Parent F K K' L D k n z)
    (g : reserve F P ≤ probe n) (pp : 0 < P) :
    LaunchTest.buffer (enlarged J P) K' (growth F.toDensity*(2*widen F P)) := by
  rintro w ⟨x,i,l⟩ u b
  apply pr.buffer x (h i) u
  apply (dist_triangle u w x).trans
  apply (add_le_add b l).trans
  unfold reserve at g
  linarith only [g,widen_pos F pp]

end
end CoulombR12.MarkPins
