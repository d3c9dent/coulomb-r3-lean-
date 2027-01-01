import CoulombR12.SignedFlight.Half

/-! The two new velocities have the original sum. Their signed gap is the Kepler velocity at the core endpoint. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SignedFlight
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

def start (P : GroupSystem n) (i : Fin n) (s b : ℝ) (B : VlasovBackground) (z : PhasePoint) :=
  ‖P.x i s-z.1‖ + ‖P.v i s+(∫ w in s..b, charge B P i w)-z.2‖

lemma start_le (ph : Actual B P) (r : Side e i j) (sig : signal B e P.t₁ ≤ G)
    (hs : s ∈ Icc 0 P.t₁) (hb : b ∈ Icc 0 P.t₁) (pos : ‖P.x i s-z.1‖ ≤ p)
    (vel : ‖(∫ w in s..b, bulkPairForce P i j w) - (z.2-P.v i s)‖ ≤ C) :
    start P i s b B z ≤ p + (2*G+C) := by
  refine add_le_add pos ?_
  rw [add_comm,←sub_sub_eq_add_sub]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (gap ph r sig hs hb) vel)

def first (P : GroupSystem n) (e : LocalEdge P) (s : ℝ) (W : R3) : PhasePoint :=
  (P.x e.left s,P.v e.left s+(1/2:ℝ) • (W-P.vRel e.left e.right s))
def second (P : GroupSystem n) (e : LocalEdge P) (s : ℝ) (W : R3) : PhasePoint :=
  (P.x e.left s,P.v e.right s-(1/2:ℝ) • (W-P.vRel e.left e.right s))

lemma split_vel (e : LocalEdge P) (s : ℝ) (W : R3) :
    first P e s W + (0,-W) = second P e s W := by
  apply Prod.ext
  · simp [first,second]
  simp only [Prod.snd_add,first,second,GroupSystem.vRel]
  module

lemma starts (ph : Actual B P) (sig : signal B e P.t₁ ≤ G)
    (hs : s ∈ Icc 0 P.t₁) (hb : b ∈ Icc 0 P.t₁)
    (pos : P.r e.left e.right s ≤ p)
    (v : ‖(∫ u in s..b, bulkPairForce P e.left e.right u) -
      (1/2:ℝ) • (W-P.vRel e.left e.right s)‖ ≤ C) :
    start P e.left s b B (first P e s W) ≤ p+(2*G+C) ∧
    start P e.right s b B (second P e s W) ≤ p+(2*G+C) := by
  constructor
  · apply start_le ph (Or.inl ⟨rfl,rfl⟩ : Side e e.left e.right) sig hs hb
    · change ‖P.x e.left s-P.x e.left s‖ ≤ p
      rw [sub_self,norm_zero]
      exact (norm_nonneg _).trans pos
    simpa only [first,add_sub_cancel_left] using v
  · apply start_le ph (Or.inr ⟨rfl,rfl⟩ : Side e e.right e.left) sig hs hb
    · change ‖P.x e.right s-P.x e.left s‖ ≤ p
      rw [norm_sub_rev]
      exact pos
    have a (t : ℝ) : bulkPairForce P e.right e.left t =
        -bulkPairForce P e.left e.right t := by
      rw [bulkPairForce,bulkPairForce,← neg_sub (P.x e.left t),coulombK_neg,smul_neg]
    simp only [a,intervalIntegral.integral_neg,second,sub_right_comm _ _ (P.v e.right s),
      sub_self,zero_sub]
    rw [neg_sub_neg,norm_sub_rev]
    exact v

end
end CoulombR12.SignedFlight
