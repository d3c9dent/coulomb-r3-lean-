import CoulombR12.CoreEstimate.Core

/-! The one-sided Kepler correction at the true pin, and the comparison of both phases. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CoreEstimate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}

open SignedFlight (start)
open Repeat (impulse)
variable {cal₀ : Calibration F.base}

def drift (cal : Calibration B) (C₇ : ℝ) :=
  SignedFlight.error B.L0 * debit cal C₇

def price (e : LocalEdge P) (cal : Calibration B) (C₇ G : ℝ) :=
  debit cal C₇ * G + (2*G+impulse P.N P.t₁ (Repeat.radius e))

structure Journey (F : FlowData a T) (cal : Calibration F.base)
    (f : Profile P e.left e.right) (C₇ β G s b t : ℝ) (K : KeplerSolution) :
    Prop extends Motion F.base cal f s β K where
  intercept : ‖K.z b - (b-s) • K.v b‖ ≤ heightCost cal C₇ * Real.log P.N * f.p
  left : ‖history P t e.left-F.toDensity.move s t (SignedFlight.first P e s (K.v b))‖ ≤
    drift cal C₇*G
  right : ‖history P t e.right-F.toDensity.move s t (SignedFlight.second P e s (K.v b))‖ ≤
    drift cal C₇*G
  left_at : ‖history P s e.left-SignedFlight.first P e s (K.v b)‖ ≤ price e cal C₇ G
  right_at : ‖history P s e.right-SignedFlight.second P e s (K.v b)‖ ≤ price e cal C₇ G

lemma launch (d : Input cal f β C₇ s H G) (m : b ∈ Icc 0 P.t₁)
    (r : SignedFlight.Side e i j) (p : SignedFlight.start P i s b B z ≤ debit cal C₇ * G) :
    ‖history P s i-z‖ ≤ price e cal C₇ G := by
  have y := SignedFlight.gap d.actual r d.signal_le d.date m
  have a := ForceGap.single_pay d.actual.ph e r d.date m
  have same : bulkPairForce P i j = Restoration.single P i j := by
    funext u
    rw [bulkPairForce,Restoration.single,d.actual.ph.size]
    rfl
  rw [same] at y
  have q := (norm_le_norm_sub_add _ _).trans (add_le_add y a)
  unfold price
  unfold SignedFlight.start at p
  refine max_le ?_ ?_
  · exact ((le_add_of_nonneg_right (norm_nonneg _)).trans p).trans
      (le_add_of_nonneg_right ((norm_nonneg _).trans q))
  have g := norm_sub_le (P.v i s+(∫ w in s..b, SignedFlight.charge B P i w)-z.2)
    (∫ w in s..b, SignedFlight.charge B P i w)
  conv_lhs at g => rw [add_sub_right_comm,add_sub_cancel_right]
  exact g.trans (add_le_add ((le_add_of_nonneg_left (norm_nonneg _)).trans p) q)

/-- The same Kepler solution works for the incoming arc and the observed arc. -/
theorem simultaneous (d : Input cal₀ f β C₇ s H G) :
    ∃ K, ∀ {b t : ℝ}, Arc f s b t H (slope f.c C₇) → Journey F cal₀ f C₇ β G s b t K := by
  obtain ⟨Y,l⟩ := extract d.actual d.signal_le d.gp.le
  obtain ⟨K,m⟩ := d.motion l
  refine ⟨K,?_⟩
  intro b t leg
  obtain ⟨c,u⟩ := close d l m leg.mid leg.short
  have sub : Icc 0 P.t₁ ⊆ Icc 0 K.T :=
    Icc_subset_Icc_right (d.actual.stop.trans_eq m.total.symm)
  have i := predict d m leg.mid leg.short c
  have h := SignedFlight.half d.actual leg.pin leg.mid (sub leg.pin) (sub leg.mid) m.count u
  rw [m.speed] at h
  have v := SignedFlight.starts d.actual d.signal_le leg.pin leg.mid le_rfl h
  have l₁ := v.1.trans d.allowance
  have l₂ := v.2.trans d.allowance
  refine ⟨m,i,?_,?_,launch d leg.mid (Or.inl ⟨rfl,rfl⟩) l₁,
    launch d leg.mid (Or.inr ⟨rfl,rfl⟩) l₂⟩
  · rw [drift,mul_assoc]
    exact SignedFlight.follow d.actual d.signal_le leg d.budget (Or.inl ⟨rfl,rfl⟩) l₁
  rw [drift,mul_assoc]
  exact SignedFlight.follow d.actual d.signal_le leg d.budget (Or.inr ⟨rfl,rfl⟩) l₂

theorem journey (d : Input cal₀ f β C₇ s H G)
    (leg : Arc f s b t H (slope f.c C₇)) : ∃ K, Journey F cal₀ f C₇ β G s b t K := by
  obtain ⟨K,j⟩ := simultaneous d
  exact ⟨K,j leg⟩

end
end CoulombR12.CoreEstimate
