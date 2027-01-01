import CoulombR12.KeplerVolume.Joint

/-! Finite-time Kepler transport with the mean velocity fixed and the free shear removed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KeplerVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {x y : R3} {z w : PhasePoint} {K : KeplerSolution}
  {N h ρ ε η δ s t a b r M C : ℝ} {i m : ℕ} {E : Set PhasePoint}

variable {a₀ T : ℝ} {F : FlowData a₀ T} {D : ℝ → ℝ} {R : Set (PhasePoint × RoughPin)}
    {U : Set DatedPin.Pin}
open CoulombR3.Section3
open TreeVolume (pre)
open Returns.Chart (switch assoc unassoc)
attribute [local irreducible] Density.move

attribute [local irreducible] run
def group (x : Sample) : R3 × DatedPin.Pin :=
  (x.2.2.1,x.1,x.2.1,x.2.2.2)

lemma group_vol : MeasurePreserving group volume volume :=
  (switch PhasePoint R3 (ℝ × R3)).comp
    ((MeasurePreserving.id (volume : Measure PhasePoint)).prod (switch ℝ R3 R3))

def before (N : ℝ) (D : ℝ → ℝ) (m : ℕ) :=
  right (fun t => run N (D t) m) ∘ left (shift (1/2)) ∘ unshear

def afterCore (F : FlowData a₀ T) (D : ℝ → ℝ) :=
  group ∘ left (back F) ∘ left (shift (-(1/2))) ∘ right (fun t => drift (-D t))

lemma before_vol (N : ℝ) (d : Measurable D) (m : ℕ) :
    MeasurePreserving (before N D m) volume volume :=
  (iterate_vol N d m).comp ((shift_vol (1/2)).comp unshear_vol)

lemma after_vol (F : FlowData a₀ T) (d : Measurable D) :
    MeasurePreserving (afterCore F D) volume volume :=
  group_vol.comp ((back_vol F).comp ((shift_vol (-(1/2))).comp (return_vol d)))

def output (F : FlowData a₀ T) (x : Sample) (v : R3) : DatedPin.Pin :=
  (F.toDensity.move (clock T x.2.1) 0
    (x.1.1,x.1.2+(1/2:ℝ) • x.2.2.2+(-(1/2:ℝ)) • v),x.2.1,v)

def Admits (F : FlowData a₀ T) (N : ℝ) (D : ℝ → ℝ) (r : ℝ)
    (U : Set DatedPin.Pin) (x : Sample) :=
  let s := clock T x.2.1
  let t := s + D x.2.1
  ∃ K : KeplerSolution, K.N = N ∧ s ∈ Icc 0 K.T ∧ t ∈ Icc 0 K.T ∧
    state K s = (pre x.2).2 ∧ ‖K.z t - D x.2.1 • K.v t‖ ≤ r ∧
    output F x (K.v t) ∈ U

theorem phase_volume (d : Measurable D) (g : ∀ x ∈ R, Admits F N D r U x) :
    volume R ≤ volume (closedBall (0:R3) r) * volume U := by
  let : IsLocallyFiniteMeasure (volume : Measure PhasePoint) := by rw [Measure.volume_eq_prod];infer_instance
  let : IsLocallyFiniteMeasure (volume : Measure RoughPin) := by rw [Measure.volume_eq_prod];infer_instance
  let : IsLocallyFiniteMeasure (volume : Measure Sample) := by rw [Measure.volume_eq_prod];infer_instance
  let : (volume : Measure Sample).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let V := closedBall (0:R3) r ×ˢ U
  have w : volume R ≤ volume (afterCore F D ⁻¹' V) := by
    apply transfer (before_vol N d)
    intro x hx
    obtain ⟨K,e,hs,ht,hz,p,i⟩ := g x hx
    let y := left (shift (1/2)) (unshear x)
    let t := clock T x.2.1+D x.2.1
    refine ⟨(y.1,y.2.1,state K t),⟨?_,i⟩,?_⟩
    · change K.z t + -D x.2.1 • K.v t ∈ closedBall (0:R3) r
      rw [neg_smul,←sub_eq_add_neg]
      exact mem_closedBall_zero_iff.mpr p
    have v := tendsto_run K hs ht
    rw [add_sub_cancel_left,hz,e] at v
    exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds v)
  exact w.trans (((after_vol F d).measure_preimage_le V).trans_eq
    (by rw [Measure.volume_eq_prod];exact Measure.prod_prod _ _))

end
end CoulombR12.KeplerVolume
