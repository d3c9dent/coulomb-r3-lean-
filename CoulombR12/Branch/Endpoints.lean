import CoulombR12.Branch.Cut

/-! Forward the new zero-time phase through arbitrary fixed volume-preserving maps. A hit somewhere costs a square of the tolerance. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Branch
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {a b T s t x₀ C M A q N R D r δ η p c d : ℝ} {B : RoughSpatialField} {P : Density T}
    {Q : Set PhasePoint} {x v w z : R3}

    {k : RoughActualCut B (-a) T} {S : Set PhasePoint} {E : Set (ℝ × PhasePoint)}
    {K c₀ : ℝ≥0∞}

def Speed (Z : ℝ → R3) (T D : ℝ) :=
  ∀ u ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖Z u - Z t‖ ≤ D*|u-t|

structure End (T D : ℝ) where
  Φ : ℝ → PhasePoint → PhasePoint
  Z : ℝ → R3
  preserves : ∀ t ∈ Icc 0 T, MeasurePreserving (Φ t) volume volume
  target : Speed Z T D

def End.ok (F : End T D) (p : ℝ) : Set PhasePoint :=
  {z | (∀ t ∈ Icc 0 T, ‖(F.Φ t z).2‖ ≤ D) ∧ Speed (fun t => (F.Φ t z).1) T D ∧
    ∃ t ∈ Icc 0 T, ‖(F.Φ t z).1 - F.Z t‖ ≤ p}

def price (T D : ℝ) := (T+1)*(1+2*D)^3*D^3*unitBallVolumeR3^2

theorem price_nn (tn : 0 ≤ T) (dn : 0 ≤ D) : 0 ≤ price T D := by
  unfold price
  positivity

theorem End.cost (F : End T D) (tn : 0 ≤ T) (dn : 0 ≤ D) (pp : 0 < p) (pu : p ≤ 1) :
    volume (F.ok p) ≤ ENNReal.ofReal (price T D * p^2) := by
  exact (rough_detached_endpoint_volume tn pp dn dn F.Φ F.Z F.preserves F.target).trans
    (ENNReal.ofReal_le_ofReal (by unfold price; gcongr))

theorem frozen (reg : Tree.Regular B a T) (j : 0 < R) (g : Small B a T R K)
    (dp : 0 < δ) (du : δ ≤ 1) (m : MeasurableSet E)
    (u : ∀ z ∈ E, z.1 ∈ Icc (-a) T ∧ ‖z.2.1‖ ≤ R)
    (dn : 0 ≤ D) (pp : 0 < p) (pu : p ≤ 1)
    (h : ∀ t (ht : t ∈ Icc (-a) T), ∃ F : End T D, ∀ z, (t,z) ∈ E → k.cut ht z ∈ F.ok p) :
    ((times a T).prod (velocities R)) E ≤
      K*ENNReal.ofReal δ + ENNReal.ofReal (factor B a T R * (δ^8)⁻¹)*
        ENNReal.ofReal (price T D*p^2)*elapsed a T := by
  refine toll (k:=k) reg j g dp du m u ?_
  intro t ht
  obtain ⟨F,hF⟩ := h t ht
  exact ⟨_,F.cost reg.origin.2 dn pp pu,hF⟩


end
end CoulombR12.Branch
