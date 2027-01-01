import CoulombR12.CycleRate.Tree

/-! Keep the lower spatial radius when choosing a family of transfer bins. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleFloor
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
open CycleDensity (Window BinFits posScale velScale to_bin_floor weight row Allows)
variable {B : ℝ} {E : I → Set RoughPin}

def Fits (N R T a H B : ℝ) (E : Set RoughPin) (ρ : RoughPin → ℝ≥0∞) :=
  ∀ j ∈ E, ρ j ≠ 0 → j.1 ∈ Icc (-a) T ∧ ∃ p q, B ≤ p ∧ Window N R H p q j (ρ j)

def valid (E : I → Set RoughPin) := {y : Config I | ∀ i, y.1 i ∈ E i}

lemma valid_m (m : ∀ i, MeasurableSet (E i)) : MeasurableSet (valid E) := by
  simp only [valid,ofPred_forall]
  exact MeasurableSet.iInter fun i => ((measurable_pi_apply i).comp measurable_fst) (m i)

def openBin (R C B : ℝ) (b : I → PairBin N) :=
  ∀ i, BinFits N R C (b i) ∧ B ≤ posScale C (b i)

lemma trunk {ρ : I → RoughPin → ℝ≥0∞} (f : ∀ i, Fits N R T a H B (E i) (ρ i))
    (hn : 1 ≤ N) (r : 1 ≤ R) (s : 0 ≤ H) (u : 2*(R+4) ≤ C) (y : Config I) (hy : y ∈ valid E) :
    (∏ i, ρ i (y.1 i)) ≤ ENNReal.ofReal (weight C H)^Fintype.card I *
      ∑ b : I → PairBin N, if openBin R C B b then row a T R C b y else 0 := by
  by_cases a₀ : ∏ i, ρ i (y.1 i) = 0
  · rw [a₀];exact bot_le
  have h (i : I) : ∃ b : PairBin N, (BinFits N R C b ∧ B ≤ posScale C b) ∧
      ((y.1 i).1 ∈ Icc (-a) T ∧ trueTime (posScale C b) (velScale C b) (y.1 i).1) ∧
      ρ i (y.1 i) ≤ ENNReal.ofReal (weight C H) *
        atom 1 (posScale C b) (velScale C b) (y.1 i).2 := by
    have nz : ρ i (y.1 i) ≠ 0 := fun e => a₀ (Finset.prod_eq_zero (Finset.mem_univ i) e)
    obtain ⟨d,_,_,lb,m⟩ := f i _ (hy i) nz
    obtain ⟨b,l,e,t,k⟩ := to_bin_floor m hn r s u
    exact ⟨b,⟨l,lb.trans e⟩,⟨d,t⟩,k⟩
  choose b fits date pay using h
  refine le_trans ?_ (mul_le_mul' le_rfl (Finset.single_le_sum
    (f:=fun b : I → PairBin N => if openBin R C B b then row a T R C b y else 0) (fun _ _ => bot_le) (Finset.mem_univ b)))
  have a₁ : Allows a T R C b (fun i => (y.1 i).1) := ⟨fun i => (fits i).1,date⟩
  rw [ite_eq_left (show openBin R C B b from fits)]
  unfold row
  rw [indicator_of_mem a₁]
  have l := Finset.prod_le_prod (s:=Finset.univ) (fun i _ => pay i)
  rwa [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ] at l

end
end CoulombR12.CycleFloor
