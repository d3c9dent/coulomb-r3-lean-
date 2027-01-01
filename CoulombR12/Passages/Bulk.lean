import CoulombR12.Passages.Realize
import CoulombR12.Passages.Density
import CoulombR3.Section2.LocalBulk

/-! Uniform physical realization on the actual prefix. Only the
ATG bulk test groups and the local primitive bound enter. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages


set_option maxHeartbeats 550000 in
theorem localProfiles_of_bulk (B : VlasovBackground) (β : ℝ) :
    ∃ ε c C Cq Θ H : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧ 1 ≤ Cq ∧ 0 < Θ ∧ 0 < H ∧
      ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample B N Ω} {outcome : Ω} {s : ℝ}
        {P : GroupSystem N} (_hP : IsPhysicalSystem B S outcome s P)
        {G : SimpleGraph (Fin N)},
        (∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
          FormsBulkTestGroupOn B P s (bulkKStar β) U) →
        ∀ e : LocalEdge P, e.IsolatedAtSpeed B ε →
          ∃ F : Profile P e.left e.right,
            F.Q = e.initialScale ∧ F.c = c ∧ F.C = C ∧ F.Cq = Cq ∧
            F.stop = B.T ∧ F.lag = cell B.T B.L0 ∧
            pulseTheta P.N F.p F.Q ≤ Θ ∧ F.h ≤ H := by
  obtain ⟨R, I, hR, hI, hIR, hbulk⟩ := localPair_profile_bounds B β
  let A : Bounds := ⟨B.L0,R,I,B.hL0,hR,hI,hIR⟩
  obtain ⟨ε,hε,uε⟩ := A.small
  have c := A.low
  have h := A.hp
  have v := A.mp
  have cq := zero_lt_one.trans_le A.one
  have g := zero_lt_one.trans_le A.high
  refine ⟨ε,A.c/A.speedFactor,A.hi*A.speedFactor,A.speedFactor^2,(A.H/2)*A.speedFactor^2,
    A.M*A.speedFactor,hε,by positivity,by positivity,one_le_pow₀ A.one,by positivity,by positivity,?_⟩
  intro N Ω _ S outcome s P hP graph hgroups e he
  obtain ⟨u, hu, hg⟩ := he
  have hs : P.t₁ = s := hP.2.2.2.1
  have hQ : 0 < P.qScale e.left e.right u :=
    P.qScale_pos_of_r_pos (P.hsep _ _ e.property.2.1 e.property.2.2 u
      (by simpa only [hP.2.2.1] using hu))
  let Z := physicalIsolatedPair hP e hQ hε.le (by simpa only [hs] using hg)
  have hZs : Z.s = P.t₁ := hs.symm
  have hZr (t : ℝ) : Z.r t = P.r e.left e.right t := rfl
  have hZq (t : ℝ) : Z.phaseScale t = P.qScale e.left e.right t := rfl
  obtain ⟨hraw, hscale⟩ := hbulk hP hgroups e.left e.right e.property.2.2
  have hrawZ : ∀ t ∈ Icc 0 Z.s, Z.rawPhaseScale t ≤ R :=
    fun t ht => hraw t (hZs ▸ ht)
  have hIs : ∀ tm ∈ Icc 0 Z.s, (∀ t ∈ Icc 0 Z.s, Z.phaseScale t ≤ Z.phaseScale tm) →
      (∫ t in (0 : ℝ)..Z.s, (Z.N * Z.r t ^ 2)⁻¹) ≤ I * Z.phaseScale tm := by
    intro tm htm hm
    have hqpos : 0 ≤ Z.phaseScale tm := by
      rw [hZq]
      exact (P.qScale_pos_of_r_pos (P.hsep _ _ e.property.2.1 e.property.2.2 tm
        (by simpa only [hP.2.2.1, ← hZs] using htm))).le
    have hUse := hscale (Z.phaseScale tm) hqpos (fun t ht => (hZq t).symm ▸ hm t (hZs.symm ▸ ht))
    have hEq : (∫ t in (0 : ℝ)..Z.s, (Z.N * Z.r t ^ 2)⁻¹) =
        P.I_int e.left e.right (Icc 0 P.t₁) := by
      rw [intervalIntegral.integral_of_le Z.hs, ← integral_Icc_eq_integral_Ioc, hZs]
      simp only [show Z.N = P.N by rfl, hZr, mul_inv, integral_const_mul, GroupSystem.I_int]
    exact hEq ▸ hUse
  have hmu : u ∈ Icc 0 Z.s := by rw [hZs]; exact hu
  have w : Condition A Z := ⟨hP.2.1.trans B.hT_le_one, rfl, ⟨u,hmu,rfl⟩,
    hrawZ,hIs,uε ε hε.le le_rfl⟩
  exact w.realize B.hT hP.2.1 hZs rfl hP.2.2.1 e.property.2 (funext hZr) (funext hZq)

end Passages
end
end CoulombR12
