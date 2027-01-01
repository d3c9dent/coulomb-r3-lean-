import CoulombR12.Fan.Route

/-! The excluded event in the original product space. It is Borel and uniform over all usable endpoint pairs. -/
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

variable {e : FanEndpointPair} {W : FanWalk n}

def disjoint (w : Fin m → FanWalk n) :=
  ∀ k l, k ≠ l → ∀ a, (w k).IsInternal a → ∀ b, (w l).IsInternal b →
    (w k).vert a ≠ (w l).vert b

def limited (F : FlowData a T) (J : Set PhasePoint) (R d ψ : ℝ)
    (C : ℕ) (e : FanEndpointPair) (y : Sample n) :=
  ∀ w : Fin (copies C) → FanWalk n, disjoint w → ¬ ∀ i, matchesTest F J R d ψ e y (w i)

theorem directory (F : FlowData a T) (R d ψ : ℝ) (C : ℕ) :
    ∀ᶠ n in atTop, ∀ {J}, Input F J R d ψ n →
    ∀ (m : ℕ) (entry : Fin m → FanEndpointPair), (m:ℝ) ≤ (n:ℝ)^(C:ℝ) →
      ∃ E : Set (Sample n), MeasurableSet E ∧ (samples F.extended (Fin n)).real E ≤
        (n:ℝ)^(-(2:ℝ)) ∧ ∀ y ∉ E, ∀ i, limited F J R d ψ C (entry i) y := by
  filter_upwards [count] with n h J g m entry size
  let S := trial F.extended n
  let L (a : FanCandidate n) := a.walk.sampleLabels
  let U (i : Fin m) (a : FanCandidate n) : Set (L a → PhasePoint) :=
    test F J R d ψ (entry i) a.walk
  have p (i) := h (fun a => (samples F.extended (Fin n)).real
    ((fun y (j : L a) => y j.1) ⁻¹' U i a)) (fun a => g.ordered (entry i) a.walk)
  have l : (Fintype.card (Fin m):ℝ) ≤ (n:ℝ)^(C:ℝ) := by simpa only [Fintype.card_fin] using size
  have := S.hP
  have o := tuples C g.base l S.hZ_iIndep S.hZ_meas L U
    (fun i a => g.read (entry i) a.walk) p
  refine ⟨_,o.1,o.2,?_⟩
  intro y hy i w hw a
  let t j := FanCandidate.ofWalk (w j)
  apply hy
  refine ⟨i,t,fun j k v => disjoint_labels (hw j k v),?_⟩
  intro j
  have e : (w j).code = (t j).walk.code := (FanCandidate.walk_code (t j)).symm
  exact (matches_iff y).mpr ((transfer y e).mp (a j))


end
end CoulombR12.Fan
