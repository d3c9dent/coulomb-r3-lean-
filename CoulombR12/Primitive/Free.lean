import CoulombR12.Primitive.Advance
import CoulombR3.Section3.KickPass

/-! The comparison flow at a negative measurement is the free shear from time zero. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Primitive
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)
open Rays
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}
variable (Y : RoughLeg (Icc (-a) T) F.base.E g)
  (acc : Accurate l F r₁ u₀ B) (sig : Signal l B a T C u₀ i g)
open PinMoment Restoration

def path (Y : RoughLeg (Icc (-a) T) F.base.E g) (s : ℝ) : PhasePoint := (Y.x s,Y.v s)

lemma center (F : FlowData a T) : 0 ∈ Icc (-a) T := ⟨neg_nonpos.mpr F.ha.le,F.origin.2⟩

lemma field_neg (F : FlowData a T) (t : ℝ) (ht : t < 0) : F.base.E t = 0 := by
  change RoughFieldData.extend T (selfField F.f) t = 0
  funext x; simp [RoughFieldData.extend,show t ∉ Icc 0 T from fun e => ht.not_ge e.1]

include sig in
lemma negative_v
    (hs : s ∈ Icc (-a) T) (z : s ≤ 0) : Y.v s = Y.v 0 := by
  have y : (∫ r in s..(0:ℝ), F.base.E r (Y.x r) + g r) = ∫ _ in s..(0:ℝ), (0:R3) := by
    apply intervalIntegral.integral_congr_Ioo_of_le z
    intro t ht
    simp only [field_neg F _ ht.2,sig.negative ht.2.le,Pi.zero_apply,add_zero]
  rw [←Y.v_equation s hs 0 (center F),intervalIntegral.integral_zero] at y
  exact (sub_eq_zero.mp y).symm

include sig in
lemma free_leg
    (hs : s ∈ Icc (-a) T) : path Y s = castPin s (path Y (pin s)) := by
  rcases le_total 0 s with y|y
  · simp [pin,max_eq_left y,castPin,min_eq_right y,path]
  have j : (∫ r in s..(0:ℝ), Y.v r) = (∫ _ in s..(0:ℝ), Y.v 0) :=
    intervalIntegral.integral_congr (by
      intro t ht
      exact negative_v Y sig (uIcc_subset_Icc hs (center F) ht) (ht.2.trans (max_le y le_rfl)))
  rw [←Y.x_equation _ hs _ (center F),intervalIntegral.integral_const,zero_sub,neg_smul] at j
  simp only [path,pin,castPin,max_eq_right y,min_eq_left y,negative_v Y sig hs y]
  exact Prod.ext (by change Y.x s = _; rw [sub_eq_iff_eq_add] at j; rw [j]; abel_nf) rfl

end
end CoulombR12.Primitive
