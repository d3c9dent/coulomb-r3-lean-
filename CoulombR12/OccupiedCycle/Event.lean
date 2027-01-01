import CoulombR12.OccupiedCycle.Weight

/-! Signed dates and occupied phases. The two-flight assumption pays for the entire family before the scales are chosen. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OccupiedCycle
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime CycleSum CycleSpeed
open CoulombR3.Section2.Background
open CycleIntegral (Data mult count cut inflate amount toll)
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {r u s t d a T C R : ℝ} {K : Set PhasePoint} {F : FlowData a T}
  {D B η D₁ δ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ}
  {l h b w f v k e g b₁ b₂ b₃ b₄ : V} {Z : V → Motion} {p q J x : V → ℝ}
  {G E : Set (V → ℝ)} {Y M U W₁ Q : ℝ}
open CycleIntegral (Plan orbits localFee)
open CycleRate (coin)
open CycleFunds (volumeCap volume_bound)
open Spread (atom)
open Returns.Chart (Dates Twin)
variable {N L κ ξ : ℝ} {z₁ z₂ : PhasePoint} {S : Threshold W ν}

structure DatesOf (a T C D : ℝ) (p q : V → ℝ) (G : Set (V → ℝ)) : Prop
    extends Lag.Scales C p q where
  dp : 0 < D
  m : MeasurableSet G
  date : ∀ t ∈ G, ∀ i, t i ∈ Icc (-a) T
  span : ∀ t ∈ G, ∀ i j, |t i-t j| ≤ C*D

structure Tests (a T C D B : ℝ) (n : ℕ) (p q : V → ℝ) (G : Set (V → ℝ)) : Prop
    extends DatesOf a T C D p q G where
  poly : ∀ i, (n:ℝ)^(-B) ≤ p i
  neg : ∀ t ∈ G, ∀ i, t i < 0 → |t i| * q i ≤ C*p i

lemma DatesOf.plan (h : DatesOf a T C D p q G) (m : MeasurableSet K) :
    Plan a T C D K (posScale C p) (velScale C q) G :=
  ⟨h.one,h.dp,fun i => mul_pos (pow_pos h.cp _) (h.pos i),
    fun i => mul_pos h.cp (h.vel i),m,h.m,h.date,h.span⟩

lemma DatesOf.max (h : DatesOf a T C D p q G) (i : V) : velScale C q i ≤ C^2 := by
  rw [velScale,sq]
  exact mul_le_mul_of_nonneg_left (h.cap i) h.cp.le

structure Budget (F : FlowData a T) (C R B η : ℝ) (K : Set PhasePoint) (n : ℕ) : Prop where
  m : MeasurableSet K
  vol : volume K ≤ ENNReal.ofReal (volumeCap R)
  power : 1 ≤ (n:ℝ)^η
  paid : Price F.toDensity K a (Local.localTime F.toDensity.M) (C^4) B η n

lemma Tests.data (h : Tests a T C D B n p q G) (b : Budget F C R B η K n) :
    Data F C D (volumeCap R) (C^4) B η K (posScale C p) (velScale C q) G n := by
  have one := one_le_pow₀ h.one (n:=2)
  refine ⟨h.plan b.m,(volume_bound R).1,b.vol,?_,?_,b.paid,
    fun t ht i => negative h.one (h.neg t ht i)⟩
  · intro i
    exact (mul_le_mul_of_nonneg_left ((h.le i).trans (h.max i)) (sq_nonneg C)).trans_eq
      (by ring)
  exact fun i => (h.poly i).trans (le_mul_of_one_le_left (h.pos i).le one)

theorem budgets (F : FlowData a T) (h : returnCondition W F.toDensity)
    (S : Threshold W ν) (R : ℝ) (small : a ≤ Local.localTime F.toDensity.M/4)
    (cp : 1 ≤ C) (pb : 0 < B) (pe : 0 < η) (pk : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∀ K ⊆ closedBall (0:PhasePoint) R, IsCompact K → Buffered S κ n K →
      Budget F C R B η K n := by
  have hp := zero_lt_one.trans_le cp
  filter_upwards [charged F h S R (Local.localTime_pos F.pos) small (pow_pos hp 4) pb pe pk,
    eventually_ge_atTop 1] with n pay nn K sub m buf
  exact ⟨m.measurableSet,(measure_mono sub).trans (volume_bound R).2,
    Real.one_le_rpow (by exact_mod_cast nn) pe.le,pay K sub m buf⟩

end
end CoulombR12.OccupiedCycle
