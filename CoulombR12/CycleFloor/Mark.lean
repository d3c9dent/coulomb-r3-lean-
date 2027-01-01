import CoulombR12.CycleFloor.Test
import CoulombR12.CycleBranch.Stand

/-! Check the lower-radius bound for exact pins, restored pins and the unused coordinate. -/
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

def thick (B : ℝ) := {x : RoughPin | B ≤ ‖(pre x).2.1‖}

lemma thick_m (B : ℝ) : MeasurableSet (thick B) :=
  measurableSet_le measurable_const pre_cont.measurable.snd.fst.norm

lemma basic (h : Sample N c R T a A) :
    Fits N R T a (fee N T a A R) B (thick B) (free N c R a T A) := by
  rintro ⟨t,z⟩ y f
  have v := show Restoration.castPin t (pre (t,z)).2 = z by simp [pre,Restoration.castPin]
  unfold free at *
  split at f
  next m =>
    rw [ite_eq_left m]
    obtain ⟨l,q⟩ := CycleDensity.measured h (s:=T) (t:=t) m f le_rfl
    rw [v] at q
    exact ⟨l,_,_,y,q⟩
  contradiction

lemma restored (h : Sample N c R T a A) (aa : a ≤ 1) (p : N⁻¹ ≤ boxScaleP0 N d)
    (b : boxScaleP0 N d ≤ 1) (s : B ≤ boxScaleP0 N d) :
    Fits N R T a (fee N T a A R) B univ (bridge N d R a T) := by
  intro j _ m
  obtain ⟨l,p,q,k,f⟩ := CycleDensity.bridge_floor h aa p b j m
  exact ⟨l,p,q,s.trans k,f⟩

open CycleBranch (stand)
lemma reference (g : Sample N c R T a A) (s : B ≤ 1) :
    Fits N R T a (fee N T a A R) B univ (stand T) := by
  intro t _ h
  have m := Set.mem_of_indicator_ne_zero h
  have l : Spread.Limited N 1 :=
    ⟨Real.rpow_le_one_of_one_le_of_nonpos g.one (by norm_num),
      Real.one_le_rpow g.one (by norm_num)⟩
  have a₁ := g.rad
  have c : (1:ℝ) ≤ tall R := le_trans (by linarith) g.height
  refine ⟨⟨(neg_nonpos.mpr g.start.le).trans m.1.1,m.1.2⟩,1,1,s,l,l,c,c,
    fun z => (z.not_ge m.1.1).elim,?_,?_⟩
  · have b := Lag.box_mem.mp m.2
    exact Lag.box_mem.mpr ⟨b.1.trans (by linarith),b.2.trans (by linarith)⟩
  rw [stand,indicator_of_mem m,one_pow,one_mul,div_one]
  exact ENNReal.one_le_ofReal.mpr g.paid

end
end CoulombR12.CycleFloor
