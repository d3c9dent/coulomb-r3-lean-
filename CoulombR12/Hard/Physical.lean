import CoulombR12.Hard.Prediction
import CoulombR12.Angles.Local
import CoulombR3.Section2.HardJoined

/-! Lemma l:hardpredict. Actual positions and velocities on the
physical prefix, including pins in the negative-time extension. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages
namespace Angles
open Profile

open Individual

universe u

set_option maxHeartbeats 1900000 in
theorem Calibration.hard {B : VlasovBackground} {D : Calibration B} {β : ℝ}
    (supply : Calibration.Supply.{u} D β) {Tbar A₀ C₇ : ℝ} (bt : 0 < Tbar) (hbt : Tbar ≤ 1)
    (ha : 0 < A₀) (h7 : 0 ≤ C₇) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∃ N₀ : ℝ,
      ∀ {N : ℕ} {Ω : Type u} [MeasurableSpace Ω]
        {S : CharacteristicSample B N Ω} {outcome : Ω} {s : ℝ}
        {P : GroupSystem N} (_hP : IsPhysicalSystem B S outcome s P)
        {G : SimpleGraph (Fin N)},
        (∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
          FormsBulkTestGroupOn B P s (bulkKStar β) U) →
        ∀ e : LocalEdge P, Isolated B e D.tol →
          secondary e (cell B.T B.L0) ≤ 1 →
          N₀ ≤ P.N → P.N ^ (7/10:ℝ) < (e.omega B.T Tbar A₀).real univ →
          signal B e P.t₁ ≤ P.N ^ (-(3/10:ℝ)) →
          ∀ t ∈ Icc (-Tbar) P.t₁,
          P.r e.left e.right (max t 0) ≤ C₇ * impact e →
          let a := max t 0
          e.initialScale / D.Cq ≤ P.qScale e.left e.right a ∧
          P.qScale e.left e.right a ≤ D.Cq * e.initialScale ∧
          ‖pinY e t‖ + ‖pinV e t‖ ≤ 2 * R₀ * D.Cq * e.initialScale ∧
          let C₁ := 1 + 6 * (R₀ * D.Cq) ^ 2
          let c₁ := (16 * D.Cq ^ 2)⁻¹
          let H := P.N ^ (-(1 / 4 : ℝ))
          ∃ Z : KeplerSolution, Z.T = B.T ∧ Z.N = P.N ∧ Z.z a = (pinY e t + (a-t) • pinV e t) ∧ Z.v a = pinV e t ∧
            (∫ t in (0 : ℝ)..B.T, (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ C₁ * e.initialScale ∧
            (∫ t in (0 : ℝ)..P.t₁, P.N⁻¹ * ‖coulombK ((P.x e.left t - P.x e.right t)) - coulombK (Z.z t)‖) ≤
              P.N ^ (-(1 / 8 : ℝ)) ∧
            (a + H ≤ B.T →
              (c₁ / (4 * C₁)) * e.initialScale ≤ ‖Z.v (a + H)‖ ∧
              (∫ t in (a + H)..B.T, (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ (2 * C₁ / c₁) ^ 2 * H) ∧
            (H ≤ a →
              (c₁ / (4 * C₁)) * e.initialScale ≤ ‖Z.v (a - H)‖ ∧
              (∫ t in (0 : ℝ)..(a - H), (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ (2 * C₁ / c₁) ^ 2 * H) := by
  obtain ⟨R,_,hR,_,_,raw⟩ := localPair_profile_bounds B β
  let W := (D.Cq / D.c)^2 + (2/B.T)*D.K2*R +
    (D.Cq * (1 + Real.log D.Cq)^2) * D.K3 * (2 + Real.log D.Cq)^2
  have hW : 0 < W := by unfold W; positivity [B.hT,D.pos2,D.pos3,zero_lt_one.trans_le hR,
    zero_lt_one.trans_le D.cq,D.cp]
  obtain ⟨N₀,predict⟩ := Passages.from_weight (R := R) (V := D.K3) B.hT ha hW D.tp.le
    D.cp D.Cp D.cq B.hL0 h7 hR D.pos2 (cell_spec B.hT B.hL0).1
  refine ⟨R,hR,max 3 N₀,?_⟩
  intro N Ω _ S outcome s P hP G groups e he sec hn hw hg t ht hpin a
  obtain ⟨F,hQ,hfc,hfC,hfq,tF,lF,hθ,_⟩ := supply hP groups e he
  obtain ⟨uF,vF⟩ := constants F tF lF hfc
  have ss : F.ss ≤ 1 := by unfold Profile.ss; rw [hQ,lF]; exact sec
  have hs := hP.2.2.2.1
  have hsT := hs.le.trans hP.2.1
  have hN3 := (le_max_left ..).trans hn
  have hpos : 0 ≤ P.t₁ := F.law.time
  have hat : a ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le ht.2 hpos⟩
  have hr := (raw hP groups _ _ e.property.2.2).1
  have hp : F.p ≤ R := by
    have h := hr _ F.htau
    exact le_trans (le_trans (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_right (by positivity))) h
  have hq := F.hq a hat
  rw [hQ,hfq] at hq
  refine ⟨hq.1,hq.2,?_,?_⟩
  · let X := P.r e.left e.right a + ‖P.vRel e.left e.right a‖
    have hx : X ≤ R * P.qScale e.left e.right a := by
      unfold GroupSystem.qScale
      rw [mul_min_of_nonneg _ _ (zero_le_one.trans hR)]
      have hle : X ≤ X + (Real.sqrt (P.N * P.r e.left e.right a))⁻¹ :=
        le_add_of_nonneg_right (by positivity)
      exact le_min (by rw [mul_one]; exact hle.trans (hr a hat))
        (hle.trans (le_mul_of_one_le_left ((show 0 ≤ X by unfold X GroupSystem.r; positivity).trans hle) hR))
    have hd : |t-a| ≤ 1 := by
      unfold a
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
        exact max_le (by linarith) (by linarith [ht.1,hbt,B.hT_le_one])
      · linarith [le_max_left t (0:ℝ)]
    have hv : ‖(t-a) • pinV e t‖ ≤ ‖pinV e t‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hd
    have hy : ‖pinY e t‖ ≤ P.r e.left e.right a + ‖pinV e t‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl hv)
    have hx' := hx.trans (mul_le_mul_of_nonneg_left hq.2 (zero_le_one.trans hR))
    change P.r e.left e.right a + ‖pinV e t‖ ≤ _ at hx'
    nlinarith [show 0 ≤ P.r e.left e.right a from norm_nonneg _]
  · obtain ⟨v,hv,hv'⟩ := Individual.relative hP he
    have hqu := P.qScale_pos_of_r_pos (F.hsep v hv)
    let Z := physicalIsolatedPair hP e hqu D.ep.le (by simpa only [hs] using hv')
    rw [LocalEdge.omega,P.pulseWeightMeasure_real_univ e.left e.right F.h0 F.hsim F.hsep
      B.hT bt ha hN3 hsT] at hw
    have hpin' : P.r e.left e.right a ≤ C₇ * F.p := hpin
    have diff (r : ℝ) (m : r ∈ Icc 0 P.t₁) := (Individual.difference hP e m).trans hg
    have pred := predict F Z ((le_max_right ..).trans hn) hN3 hP.2.1
      (hP.2.1.trans B.hT_le_one) hs.symm rfl rfl hfc hfC hfq hp uF vF lF ss le_rfl hθ hw
      (fun _ _ => rfl) (fun v hv => diff v (hs.symm ▸ hv)) a (show a ∈ Icc 0 s from hs ▸ hat) rfl (hr a hat) hpin'
    rw [hQ] at pred
    rw [show a = max t 0 from rfl, pin_return,hs]
    exact pred

end Angles
end Passages
end
end CoulombR12
