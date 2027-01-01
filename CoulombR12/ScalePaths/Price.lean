import CoulombR12.ScalePaths.Large

/-! Two edges use the endpoint separation kernel. With at least three edges both endpoints may be arbitrary. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ScalePaths
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 PathProduct ContactRules
variable {B : IntervalBackground} {C b N K D L R : ℝ} {J : Set ℝ} {k : ℕ}
    {X V Z U : ℝ → R3} {p q : Scales k} {w : Flags k}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

def Bounded (J : Set ℝ) (b N K : ℝ) (X Z : ℝ → R3) :=
  ∀ r ∈ Icc b 1, BTest J b r X Z ≤ ENNReal.ofReal (K*N^(1/3:ℝ)/b)

lemma bounded (k₀ : ℕ) (L₀ G C₀ Emax : ℝ)
    (hL₀ : 0 ≤ L₀) (hG : 0 ≤ G) (hC₀ : 0 < C₀) (hEmax : 0 ≤ Emax) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), n ≤ k₀ → ∀ (P : TestGroup n),
    P.L₀ = L₀ → P.G = G → P.C₀ = C₀ → P.Emax = Emax →
    ∀ i j, P.sim i j → ∀ b : ℝ, 0 < b → ∀ J ⊆ P.J, Bounded J b P.N K (P.x i) (P.x j) := by
  obtain ⟨K,kp,m⟩ := testGroup_BTest_le k₀ L₀ G C₀ Emax hL₀ hG hC₀ hEmax
  refine ⟨K,kp,?_⟩
  intro n hn P hp hg hc he i j h b bp J sub r hr
  apply le_trans _ (m n hn P hp hg hc he i j h b r bp (bp.trans_le hr.1))
  unfold BTest
  exact mul_le_mul_right (lintegral_mono_set sub) _

theorem price (B : IntervalBackground) (C L R K : ℝ) (ln : 0 ≤ L) (rn : 0 ≤ R)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ D : ℝ, 0 < D ∧ ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-B.Tbar) B.T → B.Short J →
    ∀ b N : ℝ, 0 < b → b ≤ 1 → 1 ≤ N →
    ∀ X V Z U : ℝ → R3, Measurable X → Measurable V → Measurable Z → Measurable U →
    (∀ t ∈ J, ‖X t‖ ≤ R) → (∀ t ∈ J, ‖Z t‖ ≤ R) →
    (k = 1 → (∀ t ∈ J, ∀ s ∈ J, ‖Z s-Z t‖ ≤ L*|t-s|) ∧ Bounded J b N K X Z) →
    ∀ p q : Scales k, (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∀ i, q i ≤ 1) →
    (∀ i, b ≤ p i*q i) → ∀ w : Flags k,
      score B J C X V Z U p q w ≤ ENNReal.ofReal (D*N^(1/3:ℝ)/b) := by
  obtain ⟨A,ap,estimate⟩ := lemma_path B C L R ln rn k hk
  refine ⟨max A (A*K),ap.trans_le (le_max_left ..),?_⟩
  intro J m d j b N bp bu hn X V Z U hx hv hz hu x z two p q pp qp qu scale w
  have np := zero_lt_one.trans_le hn
  have e := estimate J m d j b bp bu X V Z U hx hv hz hu x z p q pp qp qu scale w
  by_cases u : k = 1
  · obtain ⟨lip,bb⟩ := two u
    refine (e.1 lip).trans ((mul_le_mul_right
      (iSup_le fun r => iSup_le (bb r)) (ENNReal.ofReal A)).trans ?_)
    rw [←ENNReal.ofReal_mul ap.le,mul_div_assoc',←mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    gcongr
    exact le_max_right .. 
  · refine (e.2 (by omega)).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right ?_ bp.le))
    exact (le_max_left A (A*K)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn (by norm_num)))

end
end CoulombR12.ScalePaths
