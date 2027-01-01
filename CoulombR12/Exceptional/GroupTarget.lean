import CoulombR12.Exceptional.GroupDefect
import CoulombR12.Exceptional.Prefix

/-! Interacting targets in the launch tests. The number of pieces and
all constants are fixed before the group, its prefix and the radius.
The proof uses the original ATG occupation theorem and corrected velocity. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

namespace Application
variable {D b : ℝ} {Z : Curve} {Y : ℝ → PhasePoint} {I : Set ℝ} {z : PhasePoint}
    {m n k : ℕ}
attribute [local irreducible] Density.move

variable {N Q G : ℝ} {S : GroupSystem k} {i j : Fin k}


lemma radius_room (hn : 1 ≤ N) (hp : N ^ (-(0.499:ℝ)) ≤ p) :
    quarter N ≤ p^(0.45:ℝ) := by
  have np := zero_lt_one.trans_le hn
  refine le_trans ?_ (Real.rpow_le_rpow (Real.rpow_nonneg np.le _) hp (by norm_num : (0:ℝ) ≤ 0.45))
  rw [← Real.rpow_mul np.le]
  exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

def groupSize (P : Density T) (L G : ℝ) (k n : ℕ) :=
  max (domainSize P L) (max (domainSize P (domainSize P L))
    (max (price G k n * growth P) (k*n*3:ℝ)))

theorem group_target {k₀ : ℕ} (hk : k ≤ k₀) (h : Group P S G) (gn : 0 ≤ G)
    (o : Occ S n) (i : Fin k) (l : ∀ t ∈ S.J, ‖state S i t‖ ≤ L)
    (hp : S.N ^ (-(0.499:ℝ)) ≤ p) (d : groupSize P L G k₀ n ≤ D) :
    ∃ Z ∈ good P D p (2^(k₀*n)+2), EqOn Z (S.x i) S.J := by
  have np := S.hN
  have qp : 0 < quarter S.N := Real.rpow_pos_of_pos np _
  have t := h.dates (left_mem_Icc.mpr S.ht)
  have b := h.dates (right_mem_Icc.mpr S.ht)
  have s : boundedOn (S.x i) S.t₀ S.t₁ L := by
    refine ⟨fun u hu => (norm_fst_le _).trans (l u hu),?_⟩
    intro r hr u hu ru
    rw [dist_comm,dist_eq_norm,S.hx_int i r hr u hu,←abs_of_nonneg (sub_nonneg.mpr ru)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
      (norm_snd_le _).trans (l x (uIcc_subset_Icc hr hu (uIoc_subset_uIcc hx)))
  have cover : CoveredByIntervals (closeTimes S i) (k₀*n) (quarter S.N) :=
    CoveredByIntervals.mono_card (Nat.mul_le_mul_right n hk) (hit_cover h.large o i)
  obtain ⟨m,c,u,v,y,z,g⟩ := cut T S.t₀ S.t₁ (closeTimes S i) qp cover
  have x := radius_room h.large hp
  rw [groupSize,max_le_iff,max_le_iff,max_le_iff] at d
  obtain ⟨d₁,d₂,d₃,d₄⟩ := d
  have pr : 0 ≤ price G k n := by unfold price; positivity
  have le : price G k n ≤ price G k₀ n := by unfold price; gcongr
  refine prefix_join P t.1 S.ht b.2 (S.x i) s d₁ d₂ c u v y
    (g.trans ?_) (mul_nonneg pr qp.le) ?_ ?_
  · rw [Nat.cast_mul,←mul_assoc]
    exact mul_le_mul d₄ x qp.le ((by positivity : 0 ≤ (k₀:ℝ)*n*3).trans d₄)
  · rw [mul_right_comm]
    have up := (mul_le_mul_of_nonneg_right le (growth_pos P).le).trans d₃
    exact mul_le_mul up x qp.le ((mul_nonneg pr (growth_pos P).le).trans up)
  · intro Z e j
    obtain ⟨a,r,w⟩ := y j
    have sub : Icc (u j) (v j) ⊆ S.J := Icc_subset_Icc a w
    exact ⟨state S i,h.defect gn o sub (z j),fun _ q => e (sub q),l _ ⟨a,r.trans w⟩⟩

theorem uniform_groups (P : Density T) (k₀ : ℕ) (V : ℝ)
    (hl : 0 ≤ L) (hg : 0 ≤ G) :
    ∃ (D : ℝ) (m : ℕ), 0 < D ∧ ∀ k ≤ k₀, ∀ S : GroupSystem k,
      S.L₀ = L → Group P S G → ∀ i, (∀ t ∈ S.J, ‖state S i t‖ ≤ V) →
      ∀ p : ℝ, S.N ^ (-(0.499:ℝ)) ≤ p →
      ∃ Z ∈ good P D p m, EqOn Z (S.x i) S.J := by
  obtain ⟨n,o⟩ := occupied k₀ hl hg
  let D := max 1 (groupSize P V G k₀ n)
  refine ⟨D,2^(k₀*n)+2,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro k hk S l h i v p hp
  exact group_target hk h hg (o k hk S l h.length h.shift h.extra)
    i v hp (le_max_right ..)

end Application

end Exceptional
end
end CoulombR12
