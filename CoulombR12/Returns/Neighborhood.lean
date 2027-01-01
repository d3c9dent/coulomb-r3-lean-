import CoulombR12.Returns.Restriction

/-! Nested compact enlargements of Kₙ. The increment depends on the
fixed number of layers and is independent of the sample size. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Returns
open CoulombR3.Section2.Particles
open CoulombR3.Section4.Averages (sample_ae)
open CoulombR3.Section4.Main (iid)

def tube (K : Set PhasePoint) (r : ℝ) := {z | ∃ y ∈ K, dist z y ≤ r}

theorem compact_tube {K : Set PhasePoint} (h : IsCompact K) (r : ℝ) : IsCompact (tube K r) := by
  have e : tube K r = (fun p : PhasePoint × PhasePoint => p.1 + p.2) ''
      (K ×ˢ closedBall (0:PhasePoint) r) := by
    ext z
    constructor
    · rintro ⟨y,hy,d⟩
      exact ⟨(y,z-y),⟨hy,mem_closedBall_zero_iff.mpr (by rwa [dist_eq_norm] at d)⟩,
        add_sub_cancel ..⟩
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact ⟨x,hx,by simpa [dist_eq_norm] using mem_closedBall_zero_iff.mp hy⟩
  rw [e]
  exact (h.prod (isCompact_closedBall _ _)).image (continuous_fst.add continuous_snd)

theorem expand {K : Set PhasePoint} {r d : ℝ} {z w : PhasePoint}
    (h : z ∈ tube K r) (e : dist w z ≤ d) : w ∈ tube K (r+d) := by
  obtain ⟨y,hy,p⟩ := h
  exact ⟨y,hy,(dist_triangle w z y).trans (by linarith)⟩

variable {μ : Measure PhasePoint} {W : Weights} {p : PhasePoint → ℝ}
    {n j m : ℕ} {c : ℝ}

namespace Threshold
variable (S : Threshold W μ)

def core (p : PhasePoint → ℝ) (n : ℕ) := tsupport p ∩ {z | S.s n ≤ W.θ z}

theorem compact_core (hp : HasCompactSupport p) (n : ℕ) : IsCompact (S.core p n) :=
  (show IsCompact (tsupport p) from hp).inter_right (isClosed_le continuous_const W.θ_lip.continuous)

def layer (p : PhasePoint → ℝ) (n : ℕ) (c : ℝ) (j : ℕ) :=
  tube (S.core p n) (j * (c * S.s n))

theorem compact_layer (hp : HasCompactSupport p) (n : ℕ) (c : ℝ) (j : ℕ) :
    IsCompact (S.layer p n c j) := compact_tube (S.compact_core hp n) _

theorem start_layer (p : PhasePoint → ℝ) (n : ℕ) (c : ℝ) :
    S.layer p n c 0 = S.core p n := by
  ext z
  simp [layer,tube]

theorem next_layer {z w : PhasePoint} (h : z ∈ S.layer p n c j)
    (e : dist w z ≤ c * S.s n) : w ∈ S.layer p n c (j+1) := by
  unfold layer
  rw [Nat.cast_succ,add_mul,one_mul]
  exact expand h e

theorem layers (hp : HasCompactSupport p) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n j : ℕ, j ≤ m → ∀ z ∈ S.layer p n c j,
      S.s n/2 ≤ W.θ z ∧ S.s n/2 ≤ W.Γ z := by
  obtain ⟨L,hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (compact_tube (show IsCompact (tsupport p) from hp) 1) W.θ_lip.locallyLipschitzOn
  let c := 1 / ((m+1:ℝ) * (2*(L+1:ℝ)))
  have pc : 0 < c := by unfold c; positivity
  have eq : ((m+1:ℝ)*(2*(L+1:ℝ)))*c = 1 := by
    unfold c
    field_simp
  refine ⟨c,pc,?_⟩
  intro n j hj z hz
  obtain ⟨y,⟨hy,gy⟩,d⟩ := hz
  have ps := S.pos n
  have jle : (j:ℝ) ≤ (m:ℝ)+1 :=
    (show (j:ℝ) ≤ m by exact_mod_cast hj).trans (by linarith)
  have d₁ : dist z y ≤ (m+1:ℝ) * (c * S.s n) :=
    d.trans (mul_le_mul_of_nonneg_right jle (by positivity))
  have d₂ : 2 * ((L:ℝ)+1) * dist z y ≤ S.s n := by
    apply (mul_le_mul_of_nonneg_left d₁ (by positivity : 0 ≤ 2 * ((L:ℝ)+1))).trans
    rw [show 2 * ((L:ℝ)+1) * ((m+1:ℝ)*(c*S.s n)) =
      (((m+1:ℝ)*(2*(L+1:ℝ)))*c)*S.s n by ring,eq,one_mul]
  have d₃ : dist z y ≤ 1 := by
    nlinarith [S.bound n,dist_nonneg (x:=z) (y:=y),mul_nonneg L.coe_nonneg
      (dist_nonneg (x:=z) (y:=y))]
  have l := hl.dist_le_mul z ⟨y,hy,d₃⟩ y ⟨y,hy,by simp⟩
  rw [Real.dist_eq] at l
  change S.s n ≤ W.θ y at gy
  have e : S.s n/2 ≤ W.θ z := by
    nlinarith [(abs_le.mp l).1,dist_nonneg (x:=z) (y:=y)]
  exact ⟨e,e.trans (W.order z)⟩

end Threshold

theorem original_support (mp : Measurable p) [IsProbabilityMeasure (phaseDensity p)]
    (S : Threshold W (phaseDensity p)) (n : ℕ) :
    ∀ᵐ x ∂iid p n, x ∉ S.bad n → ∀ i, x i ∈ S.core p n := by
  have hs : ∀ᵐ z ∂phaseDensity p, z ∈ tsupport p := by
    rw [phaseDensity,ae_withDensity_iff mp.ennreal_ofReal]
    exact Eventually.of_forall fun z hz => subset_closure
      (show z ∈ Function.support p from fun he => hz (by simp [he]))
  filter_upwards [sample_ae hs n] with x hx h i
  exact ⟨hx i,(S.keep h i).le⟩

end Returns
end
end CoulombR12
