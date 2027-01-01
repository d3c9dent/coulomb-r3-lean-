import CoulombR12.Prescribed.Stop
import CoulombR12.KeplerVolume.Liouville

/-! The Borel force selector uses only the measuring date and the signed relative phase. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Prescribed
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Returns (Force)
attribute [local irreducible] Density.move Force.go
variable {T P Q D M ρ ε s t r : ℝ} {X : Type*} [MeasurableSpace X]

set_option maxHeartbeats 240000
open KeplerVolume (state run run_meas tendsto_run)
attribute [local irreducible] KeplerVolume.run
variable {N H : ℝ} {K : KeplerSolution}

def strike (N : ℝ) (K : KeplerSolution) (s H : ℝ) :=
  (Icc (s-H) (s+H)).indicator (fun u => N⁻¹ • coulombK (K.z u))

lemma strike_int (e : K.T = T) (N s H : ℝ) :
    IntegrableOn (strike N K s H) (Icc 0 T) := by
  subst T
  exact ((K.coulombK_z_cont.const_smul N⁻¹).integrableOn_compact
    isCompact_Icc).indicator measurableSet_Icc

abbrev Point := ℝ × PhasePoint

lemma measurable_limit {g : ℕ → X → PhasePoint} (m : ∀ i, Measurable (g i)) :
    ∃ f : X → PhasePoint, Measurable f ∧
      ∀ x y, Tendsto (fun i => g i x) atTop (𝓝 y) → f x = y := by
  let U := {x | ∃ c, Tendsto (fun i => g i x) atTop (𝓝 c)}
  have a : MeasurableSet U := MeasureTheory.measurableSet_exists_tendsto m
  let h (i : ℕ) := U.indicator (g i)
  have y (x) : ∃ c, Tendsto (fun i => h i x) atTop (𝓝 c) := by
    by_cases b : x ∈ U
    · simpa only [h,indicator_of_mem b] using (show ∃ c,
        Tendsto (fun i => g i x) atTop (𝓝 c) from b)
    exact ⟨0,by simp only [h,indicator_of_notMem b];exact tendsto_const_nhds⟩
  choose f l using y
  refine ⟨f,measurable_of_tendsto_metrizable (fun i => (m i).indicator a)
    (tendsto_pi_nhds.mpr l),fun x y b => ?_⟩
  have d : x ∈ U := ⟨_,b⟩
  have q := l x
  simp only [h,indicator_of_mem d] at q
  exact tendsto_nhds_unique q b

lemma limit (N : ℝ) :
    ∃ f : Point × ℝ → PhasePoint, Measurable f ∧
      ∀ K : KeplerSolution, K.N = N → ∀ s ∈ Icc 0 K.T, ∀ t ∈ Icc 0 K.T,
        f ((s,state K s),t) = state K t := by
  let g (i : ℕ) (x : Point × ℝ) := KeplerVolume.run N (x.2-x.1.1) i x.1.2
  have w : Measurable (fun x : Point × ℝ => (x.2-x.1.1,x.1.2)) := by fun_prop
  have m (i : ℕ) : Measurable (g i) := (run_meas N i).comp w
  obtain ⟨f,a,b⟩ := measurable_limit m
  refine ⟨f,a,fun K e s hs t ht => b ((s,state K s),t) _ ?_⟩
  subst N
  exact tendsto_run K hs ht

structure Recipe (T N H M ε : ℝ) where
  idx : Point → ℕ
  force : ℕ → Force T
  meas : Measurable idx
  price : ∀ i, (force i).cost ≤ M+ε
  follows : ∀ K : KeplerSolution, K.T = T → K.N = N → ∀ s ∈ Icc 0 T,
    ∀ t ∈ Icc 0 T, spent (strike N K s H) t ≤ M →
      distance t (strike N K s H) (force (idx (s,state K s))).g ≤ ε

theorem exists_recipe (nn : 0 ≤ T) (mp : 0 ≤ M) (ep : 0 < ε) (N H : ℝ) :
    Nonempty (Recipe T N H M ε) := by
  obtain ⟨f,m,l⟩ := limit N
  let U := {x : Point × ℝ | x.2 ∈ Icc (x.1.1-H) (x.1.1+H)}
  have u : MeasurableSet U := (measurableSet_le (measurable_fst.fst.sub_const H)
    measurable_snd).inter (measurableSet_le measurable_snd (measurable_fst.fst.add_const H))
  let g := U.indicator (fun x => N⁻¹ • coulombK (f x).1)
  have a : Measurable g :=
    ((measurable_const (a:=N⁻¹)).smul (measurable_coulombK.comp m.fst)).indicator u
  obtain ⟨idx,F,h,b,c⟩ := prescribe nn mp ep (f:=Function.curry g) a
  refine ⟨idx,F,h,b,fun K e z s hs t ht r => ?_⟩
  let x := (s,state K s)
  have d : EqOn (Function.curry g x) (strike N K s H) (Icc 0 T) := by
    intro y hy
    have w := l K z s (e.symm ▸ hs) y (e.symm ▸ hy)
    simp only [Function.curry,g,U,x,strike,indicator,mem_ofPred,w]
    rfl
  have i := (strike_int e N s H).congr_fun d.symm measurableSet_Icc
  have j := d.mono (Icc_subset_Icc_right ht.2)
  have y : spent (Function.curry g x) t = spent (strike N K s H) t :=
    setIntegral_congr_fun measurableSet_Icc fun _ a => congrArg norm (j a)
  refine le_trans (le_of_eq ?_) (c x i t ht (y.trans_le r))
  exact setIntegral_congr_fun measurableSet_Icc fun _ a =>
    congrArg (fun z => ‖z - (F (idx x)).g _‖) (j a).symm

end
end CoulombR12.Prescribed
