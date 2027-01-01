import CoulombR12.Prescribed.Templates

/-! Stop a fixed template at its last affordable time. Short physical prefixes keep their full forcing. -/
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

def spent (g : ℝ → R3) (t : ℝ) := ∫ u in Icc 0 t, ‖g u‖

lemma stop (nn : 0 ≤ T) (mp : 0 ≤ M) (H : Force T) :
    ∃ G : Force T, G.cost ≤ M ∧ ∀ t ∈ Icc 0 T, spent H.g t ≤ M →
      EqOn G.g H.g (Icc 0 t) := by
  let U := Icc 0 T ∩ spent H.g ⁻¹' Iic M
  have c : ContinuousOn (spent H.g) (Icc 0 T) :=
    intervalIntegral.continuousOn_primitive_Icc H.int.norm
  have p : IsCompact U := c.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc M
  have n : (0:ℝ) ∈ U := ⟨⟨le_rfl,nn⟩,show spent H.g 0 ≤ M by simpa [spent] using mp⟩
  obtain ⟨t,ht,l⟩ := p.exists_isMaxOn ⟨0,n⟩ (f:=id) continuousOn_id
  let G : Force T := ⟨(Icc 0 t).indicator H.g,H.int.indicator measurableSet_Icc⟩
  refine ⟨G,?_,fun s hs h x a => indicator_of_mem
    (Icc_subset_Icc_right (show s ≤ t from l ⟨hs,h⟩) a) H.g⟩
  have a : (fun u => ‖G.g u‖) = (Icc 0 t).indicator (fun u => ‖H.g u‖) := by
    funext u
    by_cases b : u ∈ Icc (0:ℝ) t <;> simp [G,b]
  rw [Force.cost,a,setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right (Icc_subset_Icc_right ht.1.2)]
  exact ht.2

lemma distance_le {g h : ℝ → R3} (ig : IntegrableOn g (Icc 0 T))
    (ih : IntegrableOn h (Icc 0 T)) (ht : t ≤ T) :
    distance t g h ≤ distance T g h :=
  setIntegral_mono_set (ig.sub ih).norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Icc_subset_Icc_right ht).eventuallySubset

lemma spent_le {g h : ℝ → R3} (ig : IntegrableOn g (Icc 0 t))
    (ih : IntegrableOn h (Icc 0 t)) :
    spent h t ≤ spent g t + distance t g h := by
  have j : IntegrableOn (fun a => ‖g a - h a‖) (Icc 0 t) := (ig.sub ih).norm
  rw [spent,spent,distance,← integral_add ig.norm j]
  exact integral_mono ih.norm (ig.norm.add (ig.sub ih).norm) fun u => by
    rw [norm_sub_rev,add_comm]
    exact norm_le_norm_sub_add ..

theorem prescribe (nn : 0 ≤ T) (mp : 0 ≤ M) (ep : 0 < ε) {f : X → ℝ → R3}
    (m : Measurable (Function.uncurry f)) :
    ∃ (idx : X → ℕ) (F : ℕ → Force T), Measurable idx ∧ (∀ i, (F i).cost ≤ M+ε) ∧
      ∀ x, IntegrableOn (f x) (Icc 0 T) → ∀ t ∈ Icc 0 T, spent (f x) t ≤ M →
        distance t (f x) (F (idx x)).g ≤ ε := by
  obtain ⟨idx,u,h⟩ := approximate T ep m
  choose F l p using fun i => stop nn (add_nonneg mp ep.le) (trial T i)
  refine ⟨idx,F,u,l,fun x a t ht b => ?_⟩
  have j := (trial T (idx x)).int
  have q := (distance_le a j ht.2).trans (h x a).le
  have d : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have y := p (idx x) t ht ((spent_le (a.mono_set d) (j.mono_set d)).trans (add_le_add b q))
  refine le_trans (le_of_eq ?_) q
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [y ht]

end
end CoulombR12.Prescribed
