import CoulombR12.RankTest.Open

/-! A fixed neighbourhood of the transported support on the entire time square. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RankTest
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Exceptional (dFlow blockA blockB dFlow_deriv dFlow_cont blockB_cont)
open Returns (growth)
open scoped RealInnerProductSpace Interval
variable {T a b s t r c d ε δ : ℝ} {x v w ξ η : R3} {z y : PhasePoint} {P : Density T}
attribute [local irreducible] Density.move
open Shooting Returns
open Exceptional (dPos)
variable {R p α : ℝ} {K : Set PhasePoint}

set_option maxHeartbeats 370000
theorem ae_occupied (P : Density T) (ht : 0 ≤ T) :
    ∀ᵐ z ∂phaseDensity (P.f 0), z ∈ occupied P := by
  have m : Measurable (P.f 0) :=
    (continuous_iff_continuousAt.mpr fun z =>
      (P.phaseDeriv _ (left_mem_Icc.mpr ht) z).continuousAt).measurable
  rw [phaseDensity,ae_withDensity_iff m.ennreal_ofReal]
  exact Eventually.of_forall fun z hz => subset_closure
    (show z ∈ Function.support (P.f 0) from fun he => hz (by simp [he]))

theorem nonempty (P : Density T) (ht : 0 ≤ T) : (occupied P).Nonempty := by
  have := P.prob
  exact (ae_occupied P ht).exists

abbrev Triples := ℝ × ℝ × PhasePoint

lemma at_occupied (P : Density T) (ht : 0 ≤ T) (h : S P)
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (j : infDist z (occupied P) ≤ 0) :
    2 ≤ rank (matrix P a b (P.move 0 a z)) := by
  have y : z ∈ occupied P := ((compact_occupied P ht).isClosed.mem_iff_infDist_zero
    (nonempty P ht)).mpr (le_antisymm j infDist_nonneg)
  by_cases e : b = a
  · rw [e,matrix_self P ha,id_rank]; norm_num
  rw [matrix_rank P ha hb e]
  exact reverse P h ha hb e (P.move 0 a z) (transport P (left_mem_Icc.mpr ht) ha y)

attribute [local irreducible] matrix blockB rank in
/-- A neighbourhood in the initial phase space that works simultaneously
for every nonzero lag, including arbitrarily short lags. -/
theorem buffer (P : Density T) (ht : 0 ≤ T) (h : S P) :
    ∃ r : ℝ, 0 < r ∧ Secants.Two P (tube (occupied P) r) := by
  let A := Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T ×ˢ tube (occupied P) 1
  let L (q : Triples) := matrix P q.1 q.2.1 (P.move 0 q.1 q.2.2)
  have c : Continuous L := matrix_cont P ht continuous_fst continuous_snd.fst
    (P.move_cont continuous_const continuous_fst continuous_snd.snd)
  have k : IsCompact A := isCompact_Icc.prod (isCompact_Icc.prod
    (compact_tube (compact_occupied P ht) _))
  have m : ∀ q ∈ A, infDist q.2.2 (occupied P) ≤ 0 → 2 ≤ rank (L q) := by
    rintro ⟨a,b,z⟩ ⟨ha,hb,_⟩ j
    exact at_occupied P ht h ha hb j
  obtain ⟨δ,u,g⟩ := Slices.near (g:=fun q : Triples => infDist q.2.2 (occupied P)) k ((open_rank (E:=R3) 2).preimage c)
    ((continuous_infDist_pt (occupied P)).comp continuous_snd.snd).continuousOn m
  refine ⟨min δ 1,lt_min u one_pos,?_⟩
  rintro a ha b hb e z ⟨y,hy,k'⟩
  have l : (a,b,P.move a 0 z) ∈ A :=
    ⟨ha,hb,y,hy,k'.trans (min_le_right ..)⟩
  have j : 2 ≤ rank (matrix P a b (P.move 0 a (P.move a 0 z))) :=
    g (a,b,P.move a 0 z) l ((infDist_le_dist_of_mem (x:=P.move a 0 z) hy).trans (k'.trans (min_le_left ..)))
  rwa [P.inverse_move ha (left_mem_Icc.mpr ht),matrix_rank P ha hb e] at j

theorem averaged_support (P : Density T) (ht : 0 ≤ T) (h : S P) :
    ∃ r : ℝ, 0 < r ∧ ∀ R d : ℝ, 0 < d → ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 < p →
      (tests T R d).real (restricted P (tube (occupied P) r) p) ≤ C * Secants.cost p := by
  obtain ⟨r,e,k⟩ := buffer P ht h
  exact ⟨r,e,fun R _ hd => Secants.averaged P ht k
    (compact_tube (compact_occupied P ht) _).isClosed R hd⟩

end
end CoulombR12.RankTest
