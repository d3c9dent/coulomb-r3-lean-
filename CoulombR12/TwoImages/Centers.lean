import CoulombR12.TwoImages.Frozen

/-! Project the true root and center jointly, then drop only the old root after attaching the full closed ball. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoImages
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration
open Spread Anchor
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
open TwoChords.CoreGraph
open TwoSheet
open TwoIntegral (Integrand rest mem_rest viewed allFree)
open Specification (Route Seat Core twig)
open VelocityTest (name code)
open TwoWeights (eligible Pick select Source)
open TwoLayout (cycle positions aside graph tips chosen)
open TwoIntegral (History)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
open TwoChords.Residence (base)
open Spread (PairBin)
set_option synthInstance.maxSize 900
variable {n k : ℕ} {a σ H D d μ M Q R δ t ℓ Y : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {B : SimpleGraph V}
    {s : Slots B (I ⊕ Fin 2)} {y : PhasePoint}
    {U : Full n} {r : Route w U} {g : Mount r}
variable {φ ψ : Fin 2 → ℝ} {u v : I → ℝ} {x y₀ : Config I}
    {p₀ : Seat r} {c : Pick r}
    {j : RoughPin} {p₁ p₂ : Others g.slot → RoughPin} {x₀ x₁ : PhasePoint} {m₀ : ℝ}

/-- Projection before inserting the pair-ball average. Both chord dates
are held fixed together with the true first endpoint. -/
abbrev Centered (I : Type) := (Config I × PhasePoint) × Dates

def centers (K : Set (Centered I)) := Prod.fst '' K

def lift (b : ℝ) (K : Set (Centered I)) :=
  {u : Retained I | ∃ (y : Config I) (x : PhasePoint), ((y,x),u.2) ∈ K ∧
    y.1 = u.1.1 ∧ ‖u.1.2-x‖ ≤ b}

lemma centers_compact {K : Set (Centered I)} (m : IsCompact K) :
    IsCompact (centers K) := m.image continuous_fst

lemma lift_compact {K : Set (Centered I)} (m : IsCompact K) (b : ℝ) :
    IsCompact (lift b K) := by
  let f := fun v : Centered I × PhasePoint => ((v.1.1.1.1,v.1.1.2+v.2),v.1.2)
  have e : lift b K = f '' (K ×ˢ closedBall (0:PhasePoint) b) := by
    ext v
    constructor
    · rintro ⟨w,x,k,h,l⟩
      refine ⟨(((w,x),v.2),v.1.2-x),⟨k,mem_closedBall_zero_iff.mpr l⟩,?_⟩
      simp [f,h]
    rintro ⟨⟨⟨⟨w,x⟩,z⟩,u⟩,⟨k,l⟩,rfl⟩
    exact ⟨w,x,k,rfl,by simpa [f] using mem_closedBall_zero_iff.mp l⟩
  rw [e]
  exact (m.prod (isCompact_closedBall _ _)).image (by unfold f;fun_prop)

lemma lift_mem {K : Set (Centered I)} {b : ℝ} (h : ((y₀,x₀),φ) ∈ K)
    (e : ‖x₁-x₀‖ ≤ b) : ((y₀.1,x₁),φ) ∈ lift b K :=
  ⟨y₀,x₀,h,rfl,e⟩

/-- Any compact original restriction with these retained coordinates
gives such a compact joint projection. -/
lemma joint_compact {Λ : Type} [TopologicalSpace Λ] {K : Set Λ} (k : IsCompact K)
    {y : Λ → Config I} {x : Λ → PhasePoint} {φ : Λ → Dates}
    (v : ContinuousOn y K) (m : ContinuousOn x K) (e : ContinuousOn φ K) :
    IsCompact ((fun a => ((y a,x a),φ a)) '' K) :=
  k.image_of_continuousOn ((v.prodMk m).prodMk e)

end
end CoulombR12.TwoImages
