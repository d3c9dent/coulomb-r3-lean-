import CoulombR12.ScatteringLaw.Measurable

/-! Covariance of both scattering maps under all orthogonal transformations. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatteringLaw
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open Scattering
variable {N t u Q H c C p A B R T : ℝ} {x y v w : R3} {z : PhasePoint} {k : Bool}

open Isometries (pair act)
open KeplerVolume (run)

lemma commutes (N h : ℝ) (U : R3 ≃ₗᵢ[ℝ] R3) :
    Function.Commute (⇑(pair U U)) (KeplerVolume.step N h) := by
  intro z
  simp only [KeplerVolume.step,comp_apply,KeplerVolume.drift,KeplerVolume.kick,
    KeplerVolume.accel,act,map_add,map_smul,Isometries.kernel]

lemma advance_rot (hn : 0 < N) (ht : 0 ≤ t) (hz : z.1 ≠ 0)
    (U : R3 ≃ₗᵢ[ℝ] R3) :
    pair U U (travel N z t) = travel N (pair U U z) t := by
  have h : (pair U U z).1 ≠ 0 := (map_ne_zero_iff U U.injective).mpr hz
  have a := (pair U U).continuous.continuousAt.tendsto.comp (scheme hn hz ht)
  exact tendsto_nhds_unique (a.congr' (Eventually.of_forall fun m : ℕ =>
    (commutes N (t/m) U).iterate_right m z)) (scheme hn h ht)

lemma outgoing_rot (hn : 0 < N) (hz : z.1 ≠ 0)
    (U : R3 ≃ₗᵢ[ℝ] R3) :
    U (outgoing N z) = outgoing N (pair U U z) := by
  have h : (pair U U z).1 ≠ 0 := (map_ne_zero_iff U U.injective).mpr hz
  have a := U.continuous.continuousAt.tendsto.comp (two_sided hn hz).1
  apply tendsto_nhds_unique _ (two_sided hn h).1
  exact a.congr' ((eventually_ge_atTop (0:ℝ)).mono fun t ht =>
    congrArg Prod.snd (advance_rot hn ht hz U))

theorem equivariant (hn : 0 < N) (k : Bool) (z : PhasePoint) (U : R3 ≃ₗᵢ[ℝ] R3) :
    jump N k (pair U U z) = U (jump N k z) := by
  have e : (pair U U z).1 = 0 ↔ z.1 = 0 := map_eq_zero_iff U U.injective
  by_cases hz : z.1 = 0
  · simp only [jump,e,hz,↓reduceIte,map_zero]
  simp only [jump,e,hz,↓reduceIte]
  cases k
  · have l := outgoing_rot hn (z:=Scattering.flip z) hz U
    have y : pair U U (Scattering.flip z) = Scattering.flip (pair U U z) := by
      simp [Scattering.flip,act]
    rw [y] at l
    change -outgoing _ _ = U (-outgoing _ _)
    rw [map_neg,l]
  exact (outgoing_rot hn hz U).symm

end
end CoulombR12.ScatteringLaw
