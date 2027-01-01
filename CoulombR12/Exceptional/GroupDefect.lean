import CoulombR12.Exceptional.GroupImpulse
import CoulombR12.Exceptional.Traces

/-! Defect estimate for each member of a finite interacting group. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

namespace Application
variable {D b : ℝ} {Z : Curve} {Y : ℝ → PhasePoint} {I : Set ℝ} {z : PhasePoint}
    {m n k : ℕ}
attribute [local irreducible] Density.move

variable {N Q G : ℝ} {S : GroupSystem k} {i j : Fin k}


def state (S : GroupSystem k) (i : Fin k) (t : ℝ) := (S.x i t,S.v i t)

def price (G : ℝ) (k n : ℕ) : ℝ := 2*G + k*(1+16*n)

structure Group (P : Density T) (S : GroupSystem k) (G : ℝ) : Prop where
  large : 1 ≤ S.N
  dates : S.J ⊆ Icc 0 T
  length : S.t₁-S.t₀ ≤ 1
  shift : ∀ i, ∀ t ∈ S.J, ‖S.g i t‖ ≤ G * third S.N
  force : ∀ i, ∀ t ∈ S.J, S.F i t = selfField P.f t (S.x i t)
  extra : ∀ i, ∀ t ∈ S.J, S.B i t = 0

theorem Group.velocity (h : Group P S G) (i : Fin k) (hs : s ∈ S.J) (ht : t ∈ S.J) :
    S.v i t - S.v i s - (∫ r in s..t, accel P (state S i) r) =
      (S.g i t - S.g i s) + ∫ r in s..t, pairForce S i r := by
  have sub := uIcc_subset_Icc hs ht
  have ct : ContinuousOn (state S i) S.J := (S.hx_cont i).prodMk (S.hv_cont i)
  have cf : IntervalIntegrable (accel P (state S i)) volume s t :=
    ((ca P ct h.dates).mono sub).intervalIntegrable
  have cg : IntervalIntegrable (pairForce S i) volume s t :=
    ((S.coulombSum_continuousOn i).mono sub).intervalIntegrable
  have e : S.u i t - S.u i s =
      (∫ r in s..t, pairForce S i r) + ∫ r in s..t, accel P (state S i) r := by
    rw [S.hu_int i _ hs _ ht,← intervalIntegral.integral_add cg cf]
    apply intervalIntegral.integral_congr
    intro r hr
    simp only [h.force i r (sub hr),h.extra i r (sub hr),add_zero]
    rfl
  rw [S.hv_eq i t ht,S.hv_eq i s hs,add_sub_add_comm,e]
  abel

theorem Group.defect (h : Group P S G) (gn : 0 ≤ G) (o : Occ S n)
    (sub : Icc a b ⊆ S.J) (clear : Disjoint (Icc a b) (closeTimes S i)) :
    Defect P (state S i) (Icc a b) (price G k n * quarter S.N) := by
  refine ⟨((S.hx_cont i).prodMk (S.hv_cont i)).mono sub,
    fun s hs t ht => S.hx_int i s (sub hs) t (sub ht),?_⟩
  intro s hs t ht
  have m := uIcc_subset_Icc hs ht
  change ‖S.v i t - S.v i s - ∫ r in s..t, accel P (state S i) r‖ ≤ _
  rw [h.velocity i (sub hs) (sub ht)]
  refine (norm_add_le ..).trans ?_
  have f (r) (hr : r ∈ Icc a b) := (h.shift i r (sub hr)).trans
    (mul_le_mul_of_nonneg_left (speed_order h.large) gn)
  have u := (norm_sub_le _ _).trans (add_le_add (f t ht) (f s hs))
  exact (add_le_add u (group_impulse o h.length (m.trans sub)
    (clear.mono_left m))).trans_eq (by unfold price; ring)

end Application

end Exceptional
end
end CoulombR12
