import CoulombR12.BlockSecants.Matrix

/-! A single kernel with universal numerator two works pointwise and on all truncated blocks of two test groups, including the zero-block convention. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.BlockSecants
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
variable {k m : ℕ} {X : TestGroup k} {Y : TestGroup m} {x y : R3}
  {i j : Fin k} {a b : Fin m} {A₀ L G E R s t p Q N T : ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

theorem lemma_secant (K : ℕ) (L G R E : ℝ)
    (lp : 0 ≤ L) (gp : 0 ≤ G) (rp : 0 < R) (ep : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ k m, k ≤ K → m ≤ K → ∀ X : TestGroup k, ∀ Y : TestGroup m,
    X.N = Y.N → X.t₁ = Y.t₁ →
    X.L₀ = L → X.G = G → X.C₀ = R → X.Emax = E →
    Y.L₀ = L → Y.G = G → Y.C₀ = R → Y.Emax = E →
    ∀ T A₀ : ℝ, 0 < T → X.t₁ ≤ T → 0 < A₀ →
    ∀ (i j : Fin k) (a b : Fin m), X.sim i j → Y.sim a b →
    let x t := X.x i t-X.x j t
    let y t := Y.x a t-Y.x b t
    let κ t := secantKernel 2 X.N (X.r i j t) (Y.r a b t)
    let w := blockWeight X i j T A₀
    let v := blockWeight Y a b T A₀
    (∀ t ∈ Icc 0 X.t₁, ‖coulombK (x t)-coulombK (y t)‖/X.N ≤ κ t * ‖x t-y t‖ ∧
      ‖secantMat X.N (x t) (y t)‖ ≤ κ t) ∧
    (block T X.N X.t₁ 0 = ∅ ∧ w 0 = 0 ∧ v 0 = 0) ∧
    ∀ l ≤ blockCount X.N,
      (∫ t in block T X.N X.t₁ l, κ t) ≤ C*A₀*Real.log X.N *
        Real.sqrt ((w (l-1)+w l)*(v (l-1)+v l)) := by
  obtain ⟨C,cp,q⟩ := lemma_1_3 K L G R E lp gp rp ep
  refine ⟨C,cp,?_⟩
  intro k m hk hm X Y n s xl xg xr xe yl yg yr ye T A₀ tp st ap i j a b ij ab x y κ w v
  have g := q k m hk hm X Y n s xl xg xr xe yl yg yr ye tp st ap ij ab
  refine ⟨?_,⟨block_zero ..,blockWeight_zero ..,blockWeight_zero ..⟩,?_⟩
  · intro t ht
    have px : 0 < ‖x t‖ := X.hsep i j ij.1 ij.2 t (by rwa [X.ht₀])
    have py : 0 < ‖y t‖ := Y.hsep a b ab.1 ab.2 t (by rwa [Y.ht₀,←s])
    have e := matrix X.hN (norm_pos_iff.mp px) (norm_pos_iff.mp py)
    exact ⟨e.2.1,e.2.2.1⟩
  · intro l h
    rcases l.eq_zero_or_pos with z|p
    · subst l
      simp [w,v,blockWeight_zero]
    · rw [block,ite_eq_right p.ne']
      exact g l p h

end
end CoulombR12.BlockSecants
