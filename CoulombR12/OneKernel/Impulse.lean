import CoulombR12.OneKernel.Track

/-! A bounded regular field and any integrable prescribed force give the variation budget on a signed interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OneKernel
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {a b c d x y r p q N C D E μ θ ε : ℝ} {X Y : ℝ → PhasePoint} {S : Set ℝ}

/-- The kinetic and force identities are needed only on the extended interval. -/
lemma track {g : ℝ → R3}
    (ct : Continuous X)
    (xp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, (X t).1 - (X s).1 = ∫ u in s..t, (X u).2)
    (vp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, (X t).2 - (X s).2 = ∫ u in s..t, g u)
    (gi : IntegrableOn g (Icc a b))
    (gd : (∫ t in Icc a b, ‖g t‖) ≤ D) : Track a b D X := by
  let A := fun s => ∫ u in a..s, ‖g u‖
  refine ⟨(integral_nonneg fun t => norm_nonneg (g t)).trans gd,ct,xp,A,?_⟩
  intro s hs
  have gn : IntegrableOn (fun t => ‖g t‖) (Icc a b) := gi.norm
  have h (t : ℝ) (ht : t ∈ Icc a b) : IntervalIntegrable (fun s => ‖g s‖) volume a t :=
    (gn.mono_set (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht)).intervalIntegrable
  constructor
  · dsimp only [A]
    rw [intervalIntegral.integral_of_le hs.1]
    exact ⟨integral_nonneg fun _ => norm_nonneg _,
      (setIntegral_mono_set gi.norm (Eventually.of_forall fun _ => norm_nonneg _)
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs.2)).eventuallySubset).trans gd⟩
  intro t ht e
  dsimp only [A]
  rw [dist_eq_norm,vp s hs t ht,intervalIntegral.integral_interval_sub_left (h t ht) (h s hs)]
  exact intervalIntegral.norm_integral_le_integral_norm e

lemma forced {f g : ℝ → R3} (ab : a ≤ b)
    (ct : Continuous X)
    (xp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, (X t).1 - (X s).1 = ∫ u in s..t, (X u).2)
    (vp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, (X t).2 - (X s).2 = ∫ u in s..t, f u + g u)
    (fi : IntegrableOn f (Icc a b)) (gi : IntegrableOn g (Icc a b))
    (fc : ∀ t ∈ Icc a b, ‖f t‖ ≤ C)
    (gd : (∫ t in Icc a b, ‖g t‖) ≤ D) : Track a b ((b-a)*C+D) X := by
  apply track ct xp vp (fi.add gi)
  have bound : (∫ t in Icc a b, ‖f t‖) ≤ (b-a)*C := by
    have i := setIntegral_mono_on fi.norm (integrableOn_const (s:=Icc a b) measure_Icc_lt_top.ne
      (C:=C)) measurableSet_Icc fc
    simpa only [setIntegral_const,Real.volume_real_Icc_of_le ab,smul_eq_mul] using i
  exact (integral_mono (fi.add gi).norm (fi.norm.add gi.norm) (fun t => norm_add_le _ _)).trans
    ((integral_add fi.norm gi.norm).le.trans (add_le_add bound gd))

end
end CoulombR12.OneKernel
