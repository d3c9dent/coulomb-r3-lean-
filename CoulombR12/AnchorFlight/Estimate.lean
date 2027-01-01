import CoulombR12.AnchorFlight.Setup

/-! Propagation up to the true prefix, strict improvement over both later tolerances, and a uniform phase cap on the entire signed time interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorFlight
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
open Restoration (R Rp single edgeX one_cont)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {i j : Fin n} {N M Y Z C H A D L κ ξ ψ ν ρ η μ χ δ σ ε Q W S u s t : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V}

open VelocityTest Restoration
open Anchor.Frame (cascadeOnInterval cascade_geOnInterval smooth_boundedOnInterval)
variable [Fintype V] [DecidableEq V] [Fintype I]
    {p : I → RoughPin} {φ : V → Fin n} {U : RoughSpatialField}
    {X : ℝ → Pair} {H₁ D₁ : ℝ} {f : Anchor.Frame G I}

def reach (cal : Calibration B.toVlasovBackground) (Z : ℝ) :=
  max (phaseCapOnInterval B (AnchorFlight.cap cal Z)) (2*(1+Z)+B.L0)

structure Conclusion (f : Anchor.Frame G I) (B : CoulombR12.IntervalBackground) (U : RoughSpatialField)
    (P : GroupSystem n) (φ : V → Fin n) (p : I → RoughPin)
    (X : ℝ → Pair) (C H χ : ℝ) : Prop where
  close : ∀ y t, t ∈ Icc (-B.Tbar) P.t₁ →
    ‖f.walkOnInterval B U X p y t - actual P (φ y) t‖ ≤ C*R (2*χ) n
  small : C*R (2*χ) n < R (3*χ) n
  strict : C*R (2*χ) n < R (4*χ) n
  bounded : ∀ y t, t ∈ Kick.spanOnInterval B → ‖f.walkOnInterval B U X p y t‖ ≤ H

structure Board (w : Coordinates.Range) (cal : Calibration B.toVlasovBackground)
    (A Z M χ δ μ : ℝ) (n m : ℕ) : Prop extends Paid w cal A Z M χ δ μ n where
  tiny : fee cal M m*R (2*χ) n < R (3*χ) n
  strict : fee cal M m*R (2*χ) n < R (4*χ) n
  upper : fee cal M m*R (2*χ) n ≤ 1

omit [Fintype V] [DecidableEq V] [Fintype I] in
lemma board (w : Coordinates.Range) (cal : Calibration B.toVlasovBackground)
    (M : ℝ) (m : ℕ) (a : Sizes χ δ μ) (ap : 0 < A) (zn : 0 ≤ Z) :
    ∀ᶠ n : ℕ in atTop, Board w cal A Z M χ δ μ n m := by
  have l : -(1/2:ℝ)+2*χ < -(1/2:ℝ)+3*χ := by linarith only [a.positive]
  have k : -(1/2:ℝ)+2*χ < -(1/2:ℝ)+4*χ := by linarith only [a.positive]
  filter_upwards [paid w cal M a ap zn,Anchor.pay l (fee cal M m),
    Anchor.pay k (fee cal M m),eventually_ge_atTop (1:ℕ)] with n g u v nn
  exact ⟨g,u,v,u.le.trans (Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast nn) (by linarith only [a.tiny]))⟩

theorem estimate (a : Setup w B A Z χ μ P e f φ p)
    (b : Board w cal A Z M χ δ μ n m) (card : Fintype.card V ≤ m)
    (h : Peak cal e F M δ (date f p)) (qp : P.N^(-(1/3:ℝ)) ≤ F.Q)
    (fld : Kick.FieldOnInterval B U) (i : ‖z-history P (date f p) e.left‖ ≤ R (2*χ) n) :
    Conclusion f B U P φ p (motion f cal Z n p z) (fee cal M m) (reach cal Z) χ := by
  have c := a.start i
  have pa := signed a.data h b.toPaid (a.source h.date) c.1 c.2 a.small₁ a.small₂ qp a.large
  have ph := a.data.actual.ph
  have pn := Rp (2*χ) ph.positive
  have pos := pairFee_pos cal h.mp
  have tracks : f.TracksOnInterval B P φ (motion f cal Z n p z) (R (2*χ) n)
      (pairFee cal M*R (2*χ) n) := by
    constructor
    · rw [a.left]
      exact fun t ht => (norm_fst_le _).trans (pa.2 t ht)
    · rw [a.right]
      exact fun t ht => (norm_snd_le _).trans (pa.2 t ht)
    intro y hy t ht
    exact (a.data.ordinary_bound (a.free _ hy) t ht).trans b.err
  have close (y : V) (t : ℝ) (ht : t ∈ Icc (-B.Tbar) P.t₁) :=
    (transport f a.data.actual fld tracks a.close (by positivity) (by positivity)
      pn.le y t ht).trans (affordable f card h.mp ph.positive cal χ y)
  refine ⟨close,b.tiny,b.strict,uniform fld pa.1 ?_⟩
  intro y
  have eq : actual P (φ y) 0 = history P 0 (φ y) := by simp [actual,castPin,pin]
  exact (norm_le_norm_sub_add _ (actual P (φ y) 0)).trans (add_le_add
    ((close y 0 ⟨by linarith [B.hTbar],ph.nn⟩).trans b.upper)
    (by rw [eq]; exact a.bounded _ _ ⟨le_rfl,ph.nn⟩))

end
end CoulombR12.AnchorFlight
