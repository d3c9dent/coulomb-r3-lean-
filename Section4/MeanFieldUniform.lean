import CoulombR3.Section4.MeanFieldStatement
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.MeanField
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Averages Background TreeVolume
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {P : ClassicalDensity T} {G : Background.Solution a T}
    {ρ σ : Measure PhasePoint} {A M H : ℝ} {I : Picard.Initial}


open Evolution

lemma power_mono (np : 0 < n) (cp : 0 ≤ C) (cl : C ≤ L) (hl : b ≤ d) :
    C*(n:ℝ)^(-d) ≤ L*(n:ℝ)^(-b) :=
  mul_le_mul cl (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast np)
    (neg_le_neg hl)) (by positivity) (cp.trans cl)

lemma tv_mono {F : Evolution T} (h : F.TotalVariation ε C d)
    (cp : 0 ≤ C) (cl : C ≤ L) (hl : b ≤ d) (sm : ε ≤ η) :
    F.TotalVariation η L b := by
  intro n k kp kn t ht
  apply le_trans (h kp kn t ht)
  have np := kp.trans_le kn
  refine add_le_add (power_mono np cp cl hl) (mul_le_mul cl (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))) (Real.sqrt_nonneg _) (cp.trans cl))
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast np) (by linarith)

lemma combine_one (B : ExtendedBackground) (jnt : Continuous (uncurry B.Φ))
    (h : Rates.Good B A l ε x) (v : Energy.Limits B ε x)
    (low : c ≤ l) (ls : c ≤ spacing B/2)
    (up : A ≤ C) (us : upperConst B ≤ C) :
    (ofBackground B jnt).Good ε c C x := by
  have w := Energy.Limits.weaken v ls us
  refine ⟨h.init,label_mean h,fun t ht i => (h.phase _ ht i).trans up,?_,
    fun t ht => ⟨(w t ht).1,(w t ht).2.1⟩,v.2⟩
  intro t ht i j ne
  exact (div_le_div_of_nonneg_right low (Nat.cast_nonneg n)).trans (h.apart _ ht i j ne)

/-- There is one measurable event simultaneously proving the stronger
integrated-force estimate, the bulk bounds, and parts (i) and (ii). -/
def Simultaneous (B : ExtendedBackground) (jnt : Continuous (uncurry B.Φ)) (ε : ℝ) :=
  ∃ A l c C d : ℝ, 0 < A ∧ 0 < l ∧ 0 < c ∧ 0 < C ∧ 0 < d ∧
    Energy.Success B
      (fun _ x => Rates.Good B A l ε x ∧ (ofBackground B jnt).Good ε c C x) C d ∧
    (ofBackground B jnt).TotalVariation ε C d

lemma simultaneous (B : ExtendedBackground) (jnt : Continuous (uncurry B.Φ)) (ap : 0 < A) (lp : 0 < l)
    (h : High B (fun _ x => Rates.Good B A l ε x ∧
      Energy.Limits B ε x))
    (v : ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ Marginal.TVRate B ε C d) :
    Simultaneous B jnt ε := by
  obtain ⟨w,b,wp,bp,s⟩ := Energy.success h
  obtain ⟨L,r,Lp,rp,tv⟩ := v
  let c := min l (spacing B/2)
  let C := max (max w L) (max A (upperConst B))
  have p : w ≤ C := le_max_of_le_left (le_max_left ..)
  have q : L ≤ C := le_max_of_le_left (le_max_right ..)
  have u : A ≤ C := le_max_of_le_right (le_max_left ..)
  have z : upperConst B ≤ C := le_max_of_le_right (le_max_right ..)
  refine ⟨A,l,c,C,min b r,ap,lp,lt_min lp (half_pos (spacing_pos _)),wp.trans_le p,
    lt_min bp rp,?_,tv_mono (F:=ofBackground B jnt) tv Lp.le q (min_le_right ..) le_rfl⟩
  intro n np
  obtain ⟨E,m,j,v⟩ := s n np
  refine ⟨E,m,(sub_le_sub_left (power_mono np wp.le p (min_le_left ..)) _).trans j,?_⟩
  intro x hx
  obtain ⟨g,hg⟩ := v x hx
  exact ⟨g,combine_one B jnt g hg (min_le_left ..) (min_le_right ..) u z⟩

end
end CoulombR3.Section4.MeanField
