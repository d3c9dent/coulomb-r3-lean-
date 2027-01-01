import CoulombR12.JacobiDetails.Flow

/-! Both actual differences and single-history Fréchet derivatives satisfy the same equations. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.JacobiDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open Section2.Particles Diagonal Orbit Coordinates
set_option synthInstance.maxSize 8192
variable {n : ℕ} {P Q : GroupSystem n} {V : Set (Fin n)}

theorem restrict {T : Twin P Q} {z w : ℝ → State n}
    (s : System T V z) (h : EqOn w z (Icc 0 (duration P Q))) : System T V w := by
  refine ⟨by rw [h (show (0:ℝ) ∈ Icc 0 (duration P Q) from ⟨le_rfl,T.ha⟩)]; exact s.1,
    s.2.1,fun i t ht => ?_⟩
  rw [h ht]
  exact ⟨(s.2.2 i t ht).1.congr (fun _ he => by rw [h he]) (by rw [h ht]),
    (s.2.2 i t ht).2.congr (fun _ he => by rw [h he]) (by rw [h ht])⟩

theorem two (T : Twin P Q) (h : ∀ i ∉ V, history P 0 i = history Q 0 i) :
    System T V (fun t => history P t - history Q t) := by
  apply restrict (fullvar T (history P 0 - history Q 0) (V:=V) (fun i hi => sub_eq_zero.mpr (h i hi)))
  intro t ht
  change history P t - history Q t = motion T _ _
  rw [T.l.realized (PinMoment.left ht), T.r.realized (PinMoment.right ht)]
  simp only [motion,evolution,projIcc_of_mem T.ha ht]
  exact run_sub T.ha T.l.positive T.l.initial T.r.initial ⟨t,ht⟩

theorem one (T : Twin P P) (y : Phases V) :
    System T V (fun t => fderiv ℝ (fun x : State n => run x t) (history P 0) (put V y)) := by
  apply restrict (fullvar T (put V y) (V:=V) (fun i hi => put_off i hi y))
  intro t ht
  dsimp only
  rw [(smooth_fixed T.ha T.l.positive T.l.initial ht).2.fderiv]
  simp only [motion,evolution,projIcc_of_mem T.ha ht,Twin.whole]

end
end CoulombR12.JacobiDetails
