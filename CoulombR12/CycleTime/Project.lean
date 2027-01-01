import CoulombR12.CycleLong.Charged
import CoulombR12.CycleBox.Energy

/-! Project onto two retained dates while integrating an extra small difference first. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTime
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong
open CoulombR3.Section2.Background
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}
open Returns.Chart (Twin Dates gap record record_of_hit record_meas record_finite)
variable {D B η κ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ} {z : Twin}
variable {l h b w f v : V} {m J A L D₁ δ : ℝ}

lemma project (ne : j ≠ i) (e : v ≠ i) (e' : v ≠ j) (n : w ≠ v)
    {G : Set (V → ℝ)} (mg : MeasurableSet G)
    {E : Set Dates} (me : MeasurableSet E) {g : Dates → ℝ≥0∞} (m : Measurable g)
    (sub : ∀ t ∈ G, (t i,t j) ∈ E)
    (size : ∀ t ∈ G, ∀ b, |t b - t i| ≤ A)
    (extra : ∀ t ∈ G, |t v - t w| ≤ L) :
    (∫⁻ t in G, g (t i,t j)) ≤ (∫⁻ z in E, g z) *
      (ENNReal.ofReal (2*L) * ENNReal.ofReal (2*A)^(Fintype.card V-3)) := by
  let f := G.indicator (fun t => g (t i,t j))
  have mf : Measurable f := (m.comp ((measurable_pi_apply i).prodMk
    (measurable_pi_apply j))).indicator mg
  have a (t : V → ℝ) (p : f t ≠ 0) : t ∈ G := of_not_not fun e => p (indicator_of_notMem e _)
  let K := ENNReal.ofReal (2*L) * ENNReal.ofReal (2*A)^(Fintype.card V-3)
  have k : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hm := m.indicator me
  rw [←lintegral_indicator mg,← lintegral_indicator me,
    ←lintegral_mul_const' K _ k,Measure.volume_eq_prod,
    lintegral_prod (fun z => E.indicator g z * K) (hm.mul_const K).aemeasurable]
  change (∫⁻ t, f t ∂Measure.pi fun _ => volume) ≤ _
  have a₁ := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ j⟩
  have a₂ := Finset.mem_erase.mpr ⟨e',Finset.mem_erase.mpr ⟨e,Finset.mem_univ v⟩⟩
  rw [lintegral_eq_lmarginal_univ 0,lmarginal_erase f mf (Finset.mem_univ i)]
  apply lintegral_mono
  intro x
  dsimp only
  rw [lmarginal_erase f mf a₁]
  apply lintegral_mono
  intro y
  let base := update (update (0 : V → ℝ) i x) j y
  let S := fun _ : V => Icc (x-A) (x+A)
  let U := (Finset.univ.erase i).erase j
  have atx (t : V → ℝ) (h : ∀ l ∉ U, t l = base l) : t i = x := by
    rw [h i (by simp [U]),show base i = x by simp [base,ne.symm]]
  have aty (t : V → ℝ) (h : ∀ l ∉ U, t l = base l) : t j = y :=
    (h j (by simp [U])).trans (update_self ..)
  refine (slice_box _ U base S a₂ (fun _ _ => measurableSet_Icc) mf
    (K:=E.indicator g (x,y) * ENNReal.ofReal (2*L)) ?_ ?_).trans_eq ?_
  · intro t h nz b _
    have r := size t (a t nz) b
    rw [atx t h,abs_le] at r
    exact ⟨by linarith,by linarith⟩
  · intro t h
    have u : volume (Icc (t w - L) (t w + L)) = ENNReal.ofReal (2*L) := by
      rw [Real.volume_Icc];congr 1;ring
    rw [←u,←lintegral_indicator_const measurableSet_Icc]
    apply lintegral_mono
    intro z
    by_cases b : f (update t v z) = 0
    · exact b.le.trans bot_le
    have q := a _ b
    have d := extra _ q
    have j₀ := sub _ q
    rw [update_self,update_of_ne n,abs_le] at d
    rw [update_of_ne e.symm,update_of_ne e'.symm,atx t h,aty t h] at j₀
    dsimp only [f]
    rw [indicator_of_mem q,indicator_of_mem (show z ∈ Icc (t w-L) (t w+L) from
      ⟨by linarith,by linarith⟩),indicator_of_mem j₀,update_of_ne e.symm,update_of_ne e'.symm,
      atx t h,aty t h]
  · have u (l : V) : volume (S l) = ENNReal.ofReal (2*A) := by
      unfold S; rw [Real.volume_Icc];congr 1;ring
    simp only [u,Finset.prod_const,U,Finset.card_erase_of_mem a₂,Finset.card_erase_of_mem a₁,
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,K,mul_assoc]
    rfl

end
end CoulombR12.CycleTime
