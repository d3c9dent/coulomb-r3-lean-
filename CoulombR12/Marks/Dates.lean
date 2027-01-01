import CoulombR12.Marks.Visit

/-! Low neighbours and a small physical weight make all high dates
visits. With no condition on the physical weight the primary date is
still a visit if the primary height exceeds one and the secondary is small. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Marks
open Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}

namespace Supply
variable (m : Supply cal β γ A C ψ P.N n) (H : Data B S w s P β γ A C Tbar)
include m H

theorem many (adj : low e B.T Tbar A (ψ/2))
    (sm : e.initialScale * weight e B.T Tbar A ≤ P.N^(ψ/2))
    (ht : t ∈ Icc 0 P.t₁)
    (hit : P.N^(-ψ/40) ≤ height P.N e.initialScale (Repeat.radius e) t) : touch B ψ e t := by
  have qp := ((Real.rpow_pos_of_pos P.hN _).trans_le (H.trace m.base.nat e).1)
  have rt := Repeat.regular e H.physical.2.2.1 le_rfl
  have np : 1 ≤ P.N := by linarith [m.base.three]
  have g := height_to_visit np qp m.pos (rt.pos t ht) hit
  refine m.visit H adj ht g ?_
  have c := (rate_cont H.physical e.property.2.2).mono
    (Icc_subset_Icc_right H.physical.2.2.2.1.le)
  have n (a : ℝ) (_ha : a ∈ Icc 0 P.t₁) : 0 ≤ rate P e.left e.right a := by
    unfold rate; positivity [P.hN]
  refine (weighted_mono c n ht.2).trans ((twice_bound H.hn H.hu c n).trans ?_)
  rw [uIoc_of_le H.hn,← integral_Icc_eq_integral_Ioc]
  exact (H.impulse m.base e sm).trans (mul_le_mul_of_nonneg_right
    (le_max_left ..) (wide_pos P.hN qp).le)

theorem primary_hit (adj : low e B.T Tbar A (ψ/2)) (ap : cal.Applies e)
    (sm : secondary e (cell B.T B.L0) ≤ P.N^(-ψ/40)) (h : 1 < primary e) :
    touch B ψ e (centre e) := by
  obtain ⟨F,q,c,_,_,s,l,θ,_⟩ := ap
  have np : 1 ≤ P.N := by linarith [m.base.three]
  have qp := F.hQ.trans_eq q
  have step : P.N^(-ψ/40) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos np (by linarith [m.pos])
  have g := height_to_visit np qp m.pos F.p_pos (step.trans h.le)
  refine m.visit H adj F.htau g ?_
  have ss : F.ss ≤ 1 := by unfold Profile.ss; rw [l,q]; exact sm.trans step
  have a := incoming F H.hu θ ss
  have k : F.K₂ = cal.K2 := (constants F s l c).1
  rw [q,k,c,mul_comm (radius _ _)] at a
  have u : radius P.N e.initialScale ≤ wide P.N (ψ/2) e.initialScale :=
    le_mul_of_one_le_right (radius_pos P.hN qp).le
      (Real.one_le_rpow np (half_pos m.pos).le)
  refine a.trans (mul_le_mul (le_max_right ..) u (radius_pos P.hN qp).le (major_pos cal β).le)
end Supply
end Passages.Marks
end
end CoulombR12
