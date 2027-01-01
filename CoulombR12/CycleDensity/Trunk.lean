import CoulombR12.CycleDensity.Bins

/-! Dominate all retained pin densities simultaneously, before choosing a flight or an omitted time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleDensity
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume
open Spread (Sample Limited tall fee atom PairBin px qx Bin bin)
open CycleLong (trueTime)
set_option linter.unusedSectionVars false
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {N T a s t c A R H p q u v C d : ℝ}
  {z : PhasePoint} {j : RoughPin} {ρ : RoughPin → ℝ≥0∞} {w : ℝ≥0∞}

def Allows (a T R C : ℝ) (b : I → PairBin N) (t : I → ℝ) :=
  (∀ i, BinFits N R C (b i)) ∧
  ∀ i, t i ∈ Icc (-a) T ∧ trueTime (posScale C (b i)) (velScale C (b i)) (t i)

def row (a T R C : ℝ) (b : I → PairBin N) (y : Config I) :=
  {u : Config I | Allows a T R C b (fun i => (u.1 i).1)}.indicator
    (fun u => ∏ i, atom 1 (posScale C (b i)) (velScale C (b i)) (u.1 i).2) y

lemma allows_m {X : Type} [MeasurableSpace X] {t : X → I → ℝ}
    (b : I → PairBin N) (m : Measurable t) :
    MeasurableSet {x | Allows a T R C b (t x)} := by
  simp only [Allows,ofPred_and,ofPred_forall]
  exact (MeasurableSet.iInter fun _ => MeasurableSet.const _).inter
    (MeasurableSet.iInter fun i =>
      (measurableSet_Icc.preimage ((measurable_pi_apply i).comp m)).inter
      (CycleLong.true_m.preimage ((measurable_pi_apply i).comp m)))

lemma row_m (b : I → PairBin N) : Measurable (row a T R C b) := by
  have m : Measurable (fun u : Config I => fun i => (u.1 i).1) := by fun_prop
  exact (Finset.measurable_prod _ fun i _ =>
    (Spread.atom_m ..).comp ((measurable_pi_apply i).comp measurable_fst).snd).indicator
      (allows_m b m)

lemma trunk {ρ : I → RoughPin → ℝ≥0∞} (f : ∀ i, Fits N R T a H (ρ i))
    (hn : 1 ≤ N) (r : 1 ≤ R) (s : 0 ≤ H) (u : 2*(R+4) ≤ C) (y : Config I) :
    (∏ i, ρ i (y.1 i)) ≤ ENNReal.ofReal (weight C H)^Fintype.card I *
      ∑ b : I → PairBin N, row a T R C b y := by
  by_cases a₀ : ∏ i, ρ i (y.1 i) = 0
  · rw [a₀];exact bot_le
  have h (i : I) : ∃ b : PairBin N, BinFits N R C b ∧
      ((y.1 i).1 ∈ Icc (-a) T ∧ trueTime (posScale C b) (velScale C b) (y.1 i).1) ∧
      ρ i (y.1 i) ≤ ENNReal.ofReal (weight C H) *
        atom 1 (posScale C b) (velScale C b) (y.1 i).2 := by
    have nz : ρ i (y.1 i) ≠ 0 := fun e => a₀ (Finset.prod_eq_zero (Finset.mem_univ i) e)
    obtain ⟨d,_,_,m⟩ := f i _ nz
    obtain ⟨b,l,t,k⟩ := to_bin m hn r s u
    exact ⟨b,l,⟨d,t⟩,k⟩
  choose b fits date pay using h
  refine le_trans ?_ (mul_le_mul' le_rfl (Finset.single_le_sum
    (f:=fun b : I → PairBin N => row a T R C b y) (fun _ _ => bot_le) (Finset.mem_univ b)))
  have a₁ : Allows a T R C b (fun i => (y.1 i).1) := ⟨fits,date⟩
  unfold row
  rw [indicator_of_mem a₁]
  have l := Finset.prod_le_prod (s:=Finset.univ) (fun i _ => pay i)
  rwa [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ] at l

end
end CoulombR12.CycleDensity
