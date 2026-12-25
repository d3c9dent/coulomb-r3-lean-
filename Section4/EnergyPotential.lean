import CoulombR3.Section4.EnergyTime
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}


def forceLoss (B : ExtendedBackground) (u : ℝ) (q : DoublePhase) := loss (duo B u q)
lemma forceLoss_m (B : ExtendedBackground) : Measurable (uncurry (forceLoss B)) :=
  loss_m.comp ((B.hΦ_joint.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    (B.hΦ_joint.comp (measurable_fst.prodMk measurable_snd.snd)))

lemma power_integrable (ht : t ∈ Icc 0 B.T) :
    Integrable (uncurry (forceLoss B)) ((volume.restrict (Icc 0 t)).prod (twin B 0)) := by
  have := twin_prob (origin B)
  apply over_time (forceLoss_m B) _ (C:=2*(B.C0*momentCap B 2))
  · intro u hu
    have g : u ∈ Icc 0 B.T := ⟨hu.1,hu.2.trans ht.2⟩
    exact (moved (twin_flow g) loss_m.norm).le.trans (loss_bound g)
  intro u hu
  have g : u ∈ Icc 0 B.T := ⟨hu.1,hu.2.trans ht.2⟩
  exact ((twin_flow g).integrable_comp loss_m.aestronglyMeasurable).mpr (loss_int g)

lemma pe_int (ht : t ∈ Icc 0 B.T) : Integrable (uncurry pe) (twin B t) := by
  rw [show uncurry pe = pairMoment 1 by funext q; exact (Real.rpow_one _).symm]
  exact (moment ht (p:=1) (by norm_num) (by norm_num)).1

lemma particle_pos_deriv (G : Background.Solution a T) (z : PhasePoint) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u => (G.Φ u z).1) (G.Φ t z).2 t :=
  (ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt _ (G.velocity z ht)

lemma potential_path (G : Background.Solution a T) (ht : t ∈ Icc 0 T)
    (hq : ‖q.1.1-q.2.1‖ ≠ 0)
    (h : IntervalIntegrable (fun u => forceLoss G.extended u q) volume 0 t) :
    pe (G.Φ t q.1) (G.Φ t q.2) - pe q.1 q.2 =
      ∫ u in (0:ℝ)..t, forceLoss G.extended u q := by
  let d (u : ℝ) := (G.Φ u q.1).1 - (G.Φ u q.2).1
  have e : d 0 = q.1.1-q.2.1 := by
    have z (x) : G.Φ 0 x = x := (G.eval G.origin x).trans (G.U.initial G.origin x)
    simp [d,z]
  have v : Continuous d := (G.curve q.1).fst.sub (G.curve q.2).fst
  have a := reciprocal_FTC ht.1 v.norm.continuousOn (by rwa [e]) h (by
    intro u hu ne
    have l : u ∈ Ioo 0 T := ⟨hu.1,hu.2.trans_le ht.2⟩
    exact reciprocal ((particle_pos_deriv G q.1 l).sub (particle_pos_deriv G q.2 l)) ne)
  rw [e] at a
  exact a

def powerF (B : ExtendedBackground) (t : ℝ) := ∫ z, fieldPower B t z ∂law B t

lemma potential_step (G : Background.Solution a T) (ht : t ∈ Icc 0 T) :
    potF G.extended t - potF G.extended 0 = -(∫ u in Icc 0 t, powerF G.extended u) := by
  let B := G.extended
  have j := power_integrable (B:=B) ht
  have := twin_prob (origin B)
  have p : (∫ q, pe q.1 q.2 ∂twin B t) - (∫ q, pe q.1 q.2 ∂twin B 0) =
      ∫ s in Icc 0 t, -2*powerF B s := by
    have m := twin_flow (B:=B) ht
    have i := (m.integrable_comp pe_meas.aestronglyMeasurable).mpr (pe_int ht)
    refine Eq.trans ?_ (Eq.trans (interchange ht.1 j) ?_)
    · change (∫ q, uncurry pe q ∂twin B t) - _ = _
      rw [←moved m pe_meas,←integral_sub]
      · apply integral_congr_ae
        filter_upwards [pair_apart (origin B),j.prod_left_ae] with q hq h
        exact potential_path G ht hq ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr h)
      · exact i
      exact pe_int (origin B)
    exact setIntegral_congr_fun measurableSet_Icc fun u hu =>
      (moved (twin_flow (B:=B) (t:=u) ⟨hu.1,hu.2.trans ht.2⟩) loss_m).trans
        (loss_eq_field ⟨hu.1,hu.2.trans ht.2⟩)
  rw [integral_const_mul] at p
  unfold potF
  rw [←mul_sub,p]
  ring

end
end CoulombR3.Section4.Energy
