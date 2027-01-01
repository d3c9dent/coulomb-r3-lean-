import CoulombR12.OrdinaryPins.Point

/-! Strictly positive dates and the unmodified scale budget at true physical measurements. This also treats the signed time convention before excision. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OrdinaryPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Passages
open LaunchPrice (cut scale)
open Initial (ud ud_pos)
open Excisions (gap radius)
open Filter Asymptotics
variable {a T : ℝ} {n : ℕ} {P : GroupSystem n} {A : Graph.Settings} {F : FlowData a T}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {i l : Fin n} {e : RoughPin}
    {N q r w d v C t y α : ℝ}

open ChordData (Late Pin sharp slow)

lemma cleared (nn : 1 ≤ (n:ℝ)) (h : Pin P i l e)
    (d₁ : Excisions.gap n < |e.1|) (v₁ : cut n < ‖e.2.2‖) :
    0 < e.1 ∧ Late P i l e := by
  have np := zero_lt_one.trans_le nn
  have cp : 0 < cut n := Real.rpow_pos_of_pos np _
  have b : VelocityTest.lag n ^2 ≤ Excisions.gap n * cut n := by
    rw [VelocityTest.lag,Excisions.gap,cut,←Real.rpow_mul_natCast np.le,←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le nn (by norm_num [ud])
  have ep : 0 < e.1 := by
    by_contra! y
    rcases y.eq_or_lt with eq|lt
    · exact (abs_pos.mp ((Real.rpow_pos_of_pos np _).trans d₁)) eq
    exact (not_lt_of_ge ((h.1 lt).trans b)) ((mul_lt_mul_of_pos_right d₁ cp).trans_le
      (mul_le_mul_of_nonneg_left v₁.le (abs_nonneg _)))
  exact ⟨ep,h.2 ep.le ((show slow n ≤ cut n from
    Real.rpow_le_rpow_of_exponent_le nn (by norm_num [ud])).trans v₁.le)⟩

lemma speed (nn : 1 ≤ (n:ℝ)) (vel : 4 * sharp n ≤ cut n)
    (h : Late P i l e) (u₁ : cut n < ‖e.2.2‖) :
    cut n / 2 ≤ P.qScale i l e.1 := by
  have f : ‖e.2.2-P.vRel i l e.1‖ ≤ 2*sharp n :=
    (norm_snd_le (e.2 - (history P e.1 i - history P e.1 l))).trans h.phase
  have g := u₁.trans_le ((norm_le_norm_sub_add ..).trans (add_le_add_left f _))
  exact le_min (by linarith only [LaunchPrice.one nn])
    ((show cut n/2 ≤ ‖P.vRel i l e.1‖ by linarith only [g,vel]).trans
      ((le_add_of_nonneg_left (show 0 ≤ P.r i l e.1 from norm_nonneg _)).trans
        (le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _)))))

lemma at_pin (pt : ForceTree.Point F A hn hc i l e.1 d) (h : Late P i l e) :
    P.r i l e.1 * P.qScale i l e.1 ≤ Pins.scaleBudget n d (ForceTree.weight F A hn hc i l) := by
  have z := pt.scale
  simp only [Pins.scaleAt] at z
  rw [max_eq_left h.time.1,min_eq_left h.time.2] at z
  rcases Sym2.eq_iff.mp (labels_spec hn hc s(i,l) (by simpa using pt.ne)) with b|b
  · rwa [b.1,b.2] at z
  rwa [b.1,b.2,P.r_symm l i,P.qScale_symm l i] at z

end
end CoulombR12.OrdinaryPins
