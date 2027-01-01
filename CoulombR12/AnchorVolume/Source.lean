import CoulombR12.AnchorVolume.Payment

/-! Retain the true centre and the old root on the witnessing prefix. The relative speed bound includes the saturated q scale. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval ContDiff
open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open CoulombR3.Section2.Particles Section2.Sync Diagonal Orbit Coordinates PinMoment
open TreeVolume TreeVolume.Kick
open Passages (Profile)
open Passages.Angles (Calibration)
open Anchor
open Anchor.Model (smallVelocity smallVelocity_m)
open VelocityTest (area area_fin)
open Restoration (R Rp)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {N M Y Z C H A D L κ ξ ψ ρ η μ χ δ σ ε Q W S u s t r b a T : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V} {i : I}
  {ν : I → Measure RoughPin} {J K₁ K₂ v₀ : ℝ≥0∞}
  {E : Set (Config I × PhasePoint)} {g : (I → RoughPin) × PhasePoint → ℝ≥0∞}
  {p : I → RoughPin} {j : RoughPin} {q : Config I}

open AnchorFlight (Setup Peak date motion Board fee estimate measured board paper_sizes)
open CoulombR12.Tree (μ₀ μ₁)
variable {U₀ : Passages.Graph.Settings} {U : RoughSpatialField} {clock : (I → RoughPin) → ℝ}

def width (cal : Calibration B.toVlasovBackground) (Z : ℝ) := 2*(1+Z)*cal.Cq

lemma width_pos (cal : Calibration B.toVlasovBackground) (zn : 0 ≤ Z) :
    0 < width cal Z := by unfold width;positivity [zero_lt_one.trans_le cal.cq]

lemma relative (h : Peak cal e F M δ s) (zn : 0 ≤ Z)
    (bd : ‖recorded P e.left e.right s‖ ≤ Z) :
    ‖history P s e.right-history P s e.left‖ ≤ width cal Z * F.Q := by
  have g := (F.hq _ h.date).2
  rw [h.cq] at g
  unfold width
  rw [mul_assoc]
  refine le_trans (b:=2*(1+Z) * P.qScale e.left e.right s) ?_
    (mul_le_mul_of_nonneg_left g (by positivity))
  rw [norm_sub_rev,GroupSystem.qScale]
  rcases min_choice (1:ℝ) (P.r e.left e.right s + ‖P.vRel e.left e.right s‖ +
    (Real.sqrt (P.N * P.r e.left e.right s))⁻¹) with b|b
  · rw [b,mul_one]
    exact (norm_sub_le ..).trans ((add_le_add ((norm_fst_le _).trans bd)
      ((norm_snd_le _).trans bd)).trans (by linarith))
  rw [b]
  have q := F.hsep s h.date
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by linarith))
  exact max_le (show P.r e.left e.right s ≤ _ from
    by linarith [norm_nonneg (P.vRel e.left e.right s),
      inv_nonneg.mpr (Real.sqrt_nonneg (P.N*P.r e.left e.right s))])
    (show ‖P.vRel e.left e.right s‖ ≤ _ from
      by linarith [inv_nonneg.mpr (Real.sqrt_nonneg (P.N*P.r e.left e.right s))])

variable [Fintype V] [DecidableEq V] [Fintype I] {f : Anchor.Frame G I} {φ : V → Fin n}

lemma speed (a : Setup w B A Z χ μ P e f φ p) (zn : 0 ≤ Z)
    (h : Peak cal e F M δ (date f p)) (upper : e.initialScale ≤ Q) :
    p f.slot ∈ smallVelocity (width cal Z * Q) := by
  have v := (relative h zn (a.source h.date)).trans
    (mul_le_mul_of_nonneg_left (h.speed.trans_le upper) (width_pos cal zn).le)
  have l : f.direct f.slot (unshear (p f.slot).1 (p f.slot).2) =
      history P (date f p) e.right-history P (date f p) e.left :=
    add_left_cancel (congrArg Prod.snd (a.correct 0))
  rw [←l,f.direct_norm] at v
  exact (norm_snd_le (unshear (p f.slot).1 (p f.slot).2)).trans v

/-- Data retained before projection. The old root may be measured at
any fixed function of the pins and may already have an error of B₁. -/
def Witness (w : Coordinates.Range) (cal : Calibration B.toVlasovBackground)
    (U₀ : Passages.Graph.Settings) (Z M Q : ℝ) (n : ℕ)
    (f : Anchor.Frame G I) (clock : (I → RoughPin) → ℝ) (q : Config I) (z : PhasePoint) :=
  ∃ (P : GroupSystem n) (e : LocalEdge P) (φ : V → Fin n) (Λ : Finset ℝ) (d m₀ : ℝ),
    Dates.Ready cal U₀ w.p Λ d m₀ P ∧ ¬Passages.Marks.marked B.toVlasovBackground U₀.ψ e ∧
    Setup w B U₀.A Z μ₁ μ₀ P e f φ q.1 ∧
    (q.1 f.slot).1 ≤ P.t₁ ∧
    (P.N^(-U₀.ψ/100) ≤ Passages.Angles.primary e → (q.1 f.slot).1 ∈ Dates.band e M) ∧
    e.initialScale ≤ Q ∧ z = history P (date f q.1) e.left ∧
    clock q.1 ∈ Icc (-B.Tbar) P.t₁ ∧
    ‖q.2 - actual P (φ f.layout.root) (clock q.1)‖ ≤ R (2*μ₁) n

end
end CoulombR12.AnchorVolume
