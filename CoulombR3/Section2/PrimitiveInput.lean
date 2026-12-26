import CoulombR3.Section2.HardJoined
open MeasureTheory Set Filter
open scoped Interval ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1
noncomputable section
variable {N : ℕ} {P : GroupSystem N}

def Primitive (e : LocalEdge P) (B : VlasovBackground) (g : ℝ → R3) : Prop :=
  let u := fun t => P.vRel e.left e.right t - g t
  ∀ t ∈ Icc 0 P.t₁, u t - u 0 =
    ∫ r in (0:ℝ)..t, ((2 / P.N) • coulombK (P.x e.left r - P.x e.right r) +
      (B.E r (P.x e.left r) - B.E r (P.x e.right r)))

def PrimitiveIsolation (e : LocalEdge P) (B : VlasovBackground) (ε : ℝ) : Prop :=
  ∃ g, Primitive e B g ∧ ∃ u ∈ Icc 0 P.t₁, ∀ t ∈ Icc 0 P.t₁,
    ‖g t‖ ≤ ε * P.qScale e.left e.right u

section
variable {Ω : Type*} [MeasurableSpace Ω] {B : VlasovBackground}
  {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ}
theorem primitive_eq (hP : IsPhysicalSystem B S ω s P) (e : LocalEdge P)
    {g} (hg : Primitive e B g) {t} (ht : t ∈ Icc 0 s) :
    localPairCorrection B P e.left e.right t = g t - g 0 := by
  have eq := (local_pair_corrected_equation hP (i := e.left) (j := e.right)
    e.property.2.2 (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl,hP.1⟩) ht).trans
    (hg t (by rwa [hP.2.2.2.1])).symm
  have hz : localPairCorrection B P e.left e.right 0 = 0 := by
    simp [localPairCorrection,bulkRemainderIntegral]
  simp only [GroupSystem.vRel,hz,sub_zero] at eq
  linear_combination (norm := abel) -eq

theorem normalize_primitive (hP : IsPhysicalSystem B S ω s P) (e : LocalEdge P)
    {ε : ℝ} (h : PrimitiveIsolation e B (ε/2)) : e.IsolatedAtSpeed B ε := by
  obtain ⟨g,hg,u,hu,hh⟩ := h
  refine ⟨u,hu,?_⟩
  intro t ht
  rw [primitive_eq hP e hg (by rwa [← hP.2.2.2.1] : t ∈ Icc 0 s)]
  exact (norm_sub_le ..).trans (by linarith [hh t ht,hh 0 ⟨le_rfl,ht.1.trans ht.2⟩])
end

def rebase (Z : IsolatedPair) (v : R3) : IsolatedPair :=
  { Z with
    u := fun t => Z.u t - v
    g := fun t => Z.g t + v
    ε₀ := Z.ε₀ + ‖v‖ / Z.Q
    hε₀ := add_nonneg Z.hε₀ (div_nonneg (norm_nonneg _) Z.hQ.le)
    hu_cont := Z.hu_cont.sub continuousOn_const
    hv_eq := fun t ht => by rw [Z.hv_eq t ht]; abel
    hg_le := fun t ht => by
      rw [add_mul,div_mul_cancel₀ _ Z.hQ.ne']
      exact (norm_add_le ..).trans (add_le_add (Z.hg_le t ht) le_rfl)
    hu_int := fun a ha b hb => by rw [sub_sub_sub_cancel_right,Z.hu_int a ha b hb] }

theorem pulse_from_primitive (B : ExtendedBackground) (β : ℝ) :
    ∃ ε c C Cq Θ : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧ 1 ≤ Cq ∧ 0 < Θ ∧
      ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample B.toVlasovBackground N Ω} {ω : Ω} {s : ℝ}
        {P : GroupSystem N} (hP : IsPhysicalSystem B.toVlasovBackground S ω s P)
        {G : SimpleGraph (Fin N)},
        (∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
          FormsBulkTestGroupOn B.toVlasovBackground P s (bulkKStar β) U) →
        ∀ e : LocalEdge P, PrimitiveIsolation e B.toVlasovBackground ε →
          ∀ τ ∈ Icc 0 P.t₁, (∀ t ∈ Icc 0 P.t₁, P.r e.left e.right τ ≤ P.r e.left e.right t) →
          ∃ F : PulseProfile P e.left e.right,
            F.tau = τ ∧ F.Q = e.initialScale ∧ F.c = c ∧ F.C = C ∧ F.Cq = Cq ∧
            pulseTheta P.N F.p F.Q ≤ Θ := by
  obtain ⟨ε,c,C,Cq,Θ,hε,hc,hC,hCq,hΘ,prof⟩ := pulse_minimum_profile B β
  refine ⟨ε/2,c,C,Cq,Θ,half_pos hε,hc,hC,hCq,hΘ,?_⟩
  intro N Ω _ S ω s P hP G groups e he
  exact prof hP groups e (normalize_primitive hP e he)

set_option maxHeartbeats 3000000 in
theorem hardpredict_from_primitive (B : ExtendedBackground) (β : ℝ) {A₀ C₇ : ℝ}
    (ha : 0 < A₀) (h7 : 0 ≤ C₇) :
    ∃ ε R₀ Cq : ℝ, 0 < ε ∧ 1 ≤ R₀ ∧ 1 ≤ Cq ∧ ∃ N₀ : ℝ,
      ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample B.toVlasovBackground N Ω} {ω : Ω} {s : ℝ}
        {P : GroupSystem N} (hP : IsPhysicalSystem B.toVlasovBackground S ω s P)
        {G : SimpleGraph (Fin N)},
        (∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
          FormsBulkTestGroupOn B.toVlasovBackground P s (bulkKStar β) U) →
        ∀ e : LocalEdge P, PrimitiveIsolation e B.toVlasovBackground ε →
          ∀ τ ∈ Icc 0 P.t₁, (∀ t ∈ Icc 0 P.t₁, P.r e.left e.right τ ≤ P.r e.left e.right t) →
          N₀ ≤ P.N → P.N ^ (7/10:ℝ) < (e.omega B.T B.Tbar A₀).real univ →
          (∃ g, Primitive e B.toVlasovBackground g ∧ ∀ u ∈ Icc 0 P.t₁,
            ‖g u‖ ≤ P.N ^ (-(3/10:ℝ))) →
          ∀ t ∈ Icc (-B.Tbar) P.t₁,
          P.r e.left e.right (max t 0) ≤ C₇ * P.r e.left e.right τ →
          let a := max t 0
          e.initialScale / Cq ≤ P.qScale e.left e.right a ∧
          P.qScale e.left e.right a ≤ Cq * e.initialScale ∧
          ‖pinY e t‖ + ‖pinV e t‖ ≤ 2 * R₀ * Cq * e.initialScale ∧
          let C₁ := 1 + 6 * (R₀ * Cq) ^ 2
          let c₁ := (16 * Cq ^ 2)⁻¹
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
  obtain ⟨ε,c,C,Cq,Θ,hε,hc,hC,hCq,hΘ,prof⟩ := pulse_minimum_profile B β
  obtain ⟨R,_,hR,_,_,raw⟩ := localPair_profile_bounds B.toVlasovBackground β
  let W := (Cq / c) ^ 2 + (2 / B.T) * (2 / c ^ 2) * R +
        (Cq * (1 + Real.log Cq) ^ 2) * (c ^ 3)⁻¹ * (2 + Real.log Cq) ^ 2
  have hW : 0 < W := by unfold W; positivity [B.hT]
  obtain ⟨N₀,predict⟩ := hardpredict_from_weight (R := R) B.hT ha hW hΘ.le hc hC hCq
    B.hL0 h7 hR
  refine ⟨ε/2,R,Cq,half_pos hε,hR,hCq,max 3 N₀,?_⟩
  intro N Ω _ S ω s P hP G groups e he τ hτ hmin hn hw hg t ht hpin a
  have he := normalize_primitive hP e he
  obtain ⟨g,hg0,hg⟩ := hg
  obtain ⟨F,hτ',hQ,hfc,hfC,hfq,hθ⟩ := prof hP groups e he τ hτ hmin
  have hs := hP.2.2.2.1
  have hsT := hs.le.trans hP.2.1
  have hN3 := (le_max_left ..).trans hn
  have hpos : 0 ≤ P.t₁ := hτ.1.trans hτ.2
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
        exact max_le (by linarith) (by linarith [ht.1,B.hTbar_le,B.hT_le_one])
      · linarith [le_max_left t (0:ℝ)]
    have hv : ‖(t-a) • pinV e t‖ ≤ ‖pinV e t‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hd
    have hy : ‖pinY e t‖ ≤ P.r e.left e.right a + ‖pinV e t‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl hv)
    have hx' := hx.trans (mul_le_mul_of_nonneg_left hq.2 (zero_le_one.trans hR))
    change P.r e.left e.right a + ‖pinV e t‖ ≤ _ at hx'
    nlinarith [show 0 ≤ P.r e.left e.right a from norm_nonneg _]
  · obtain ⟨u,hu,hu'⟩ := he
    have hqu := P.qScale_pos_of_r_pos (F.hsep u hu)
    let Z₀ := physicalIsolatedPair hP e hqu hε.le (by simpa only [hs] using hu')
    let Z := rebase Z₀ (g 0)
    have small (v) (hv : v ∈ Icc 0 s) : ‖Z.g v‖ ≤ P.N ^ (-(3/10:ℝ)) := by
      change ‖localPairCorrection B.toVlasovBackground P e.left e.right v + g 0‖ ≤ _
      rw [primitive_eq hP e hg0 hv,sub_add_cancel]
      exact hg v (by rwa [hs])
    rw [LocalEdge.omega,P.pulseWeightMeasure_real_univ e.left e.right F.h0 F.hsim F.hsep
      B.hT B.hTbar ha hN3 hsT] at hw
    have hpin' : P.r e.left e.right a ≤ C₇ * F.p := by
      unfold PulseProfile.p
      rwa [hτ']
    have pred := predict F Z ((le_max_right ..).trans hn) hN3 hP.2.1
      (hP.2.1.trans B.hT_le_one) hs.symm rfl rfl hfc hfC hfq hp le_rfl hθ hw
      (fun _ _ => rfl) small a (show a ∈ Icc 0 s from hs ▸ hat) rfl (hr a hat) hpin'
    rw [hQ] at pred
    rw [show a = max t 0 from rfl, pin_return,hs]
    exact pred
end
end CoulombR3.Section2

