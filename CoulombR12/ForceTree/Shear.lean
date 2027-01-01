import CoulombR12.ForceTree.Point

/-! The support of the initial-time atom bounds the displacement from the artificial signed clock. No velocity close to zero is divided out. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ForceTree
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe
open Exceptional hiding high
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
open Rays Primitive
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}
variable {k : Fin n} (delta : r₁.δ' ≤ r₁.p.deltaStar) (term : Graph.Terminal r₁ D₀ Z n)
    (inj : Injective σ)
open PinMoment
variable (q₀ : Point F u₀ hn hc i j t d) (dp : d+Monitor.α₀/2 ≤ 1/10)
    (start₀ : Graph.Start F.base r₁ r₁.c u₀.ψ (trial F.extended n) x.val)

include h start₀ in
lemma velocity (i j : Fin n) : ‖B.vRel i j 0‖ ≤ 2*F.base.C0 := by
  have u (i) : ‖B.v i 0‖ ≤ F.base.C0 := by
    have v : ‖(x.val i).2‖ ≤ F.base.C0 :=
      (le_add_of_nonneg_left (norm_nonneg (x.val i).1)).trans (start₀.state i)
    rw [←h.orbit.input] at v
    exact v
  rw [two_mul]
  exact (norm_sub_le ..).trans (add_le_add (u i) (u j))

include h q₀ dp start₀ in
lemma shear (cp : 1 ≤ C) (bound : 2*F.base.C0 ≤ C) :
    |min t 0| * ‖B.vRel i j (pin t)‖ ≤ C*TreeVolume.here n := by
  have cn := zero_le_one.trans cp
  rcases le_total t 0 with r|r
  · have pos := B.qScale_pos_of_r_pos (B.hsep _ _ (by rw [hc]) q₀.ne 0
      (show (0:ℝ) ∈ Icc B.t₀ B.t₁ from ⟨h.setup.h0.le,h.pos.le⟩))
    have w := q₀.radius dp h.pos.le
    rw [pin,max_eq_right r] at w
    have a : |t| * B.qScale i j 0 ≤ B.r i j 0 := by
      rw [abs_of_nonpos r]
      exact (le_div_iff₀ pos).mp ((neg_le.mp q₀.date).trans (min_le_right ..))
    have k := TreeVolume.vel_scale cp ((velocity h start₀ i j).trans bound)
    rw [pin,max_eq_right r,min_eq_left r]
    exact (mul_le_mul_of_nonneg_left k (abs_nonneg _)).trans (by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (a.trans w) cn)
  rw [min_eq_right r,abs_zero,zero_mul]
  unfold TreeVolume.here; positivity

include h q₀ dp start₀ in
lemma segment (cp : 1 ≤ C) (bound : 2*F.base.C0 ≤ C) :
    ‖(Restoration.segment B i j t).1‖ ≤ (1+C)*TreeVolume.here n := by
  rw [add_mul,one_mul]
  have k : ‖min t 0 • B.vRel i j (pin t)‖ ≤ C*TreeVolume.here n := by
    rw [norm_smul,Real.norm_eq_abs]
    exact shear h q₀ dp start₀ cp bound
  exact (norm_add_le ..).trans (add_le_add (q₀.radius dp h.pos.le) k)

end
end CoulombR12.ForceTree
