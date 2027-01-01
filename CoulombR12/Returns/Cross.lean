import CoulombR12.Returns.Overlap

/-! Two launch maps integrated against the same observation parameters.
No independence between the two observation times is used. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Returns.Overlap
variable {X : Type*} [MeasurableSpace X]

structure Family (X : Type*) [MeasurableSpace X] where
  domain : Set (X × R3)
  measurable : MeasurableSet domain
  target : X × R3 → R3
  map : Measurable target

variable (F G : Family X) (R p : ℝ)

def Family.atParam (q : X) : Flight where
  domain := Prod.mk q ⁻¹' F.domain
  measurable := F.measurable.preimage (measurable_const.prodMk measurable_id)
  target v := F.target (q,v)
  map := F.map.comp (measurable_const.prodMk measurable_id)

def common := {a : X × Pair | a.2 ∈ close (F.atParam a.1) (G.atParam a.1) p}

theorem common_meas : MeasurableSet (common F G p) := by
  let l : X × Pair → X × R3 := fun a => (a.1,a.2.1)
  let r : X × Pair → X × R3 := fun a => (a.1,a.2.2)
  have ml : Measurable l := measurable_fst.prodMk measurable_snd.fst
  have mr : Measurable r := measurable_fst.prodMk measurable_snd.snd
  exact (measurableSet_le ((F.map.comp ml).dist (G.map.comp mr)) (measurable_const (a:=p))).inter
    ((F.measurable.preimage ml).inter (G.measurable.preimage mr))

variable (μ : Measure X) [IsFiniteMeasure μ]

/-- Integrate the velocity-pair estimate, allowing the balancing parameter
to be chosen after the radius and before the launch and observation variables. -/
theorem integrated (hp : 0 < p) {l : ℝ} (hl : 0 ≤ l) :
    2*l * (μ.prod (pairs R)).real (common F G p) ≤
    8 * (l^2 * (μ.prod (pairs R)).real (common F F (4*p)) +
      (μ.prod (pairs R)).real (common G G (4*p))) := by
  obtain ⟨i,e⟩ := fibre_fubini (μ:=μ) (ν:=pairs R) (common_meas F G p)
  obtain ⟨a,f⟩ := fibre_fubini (μ:=μ) (ν:=pairs R) (common_meas F F (4*p))
  obtain ⟨b,g⟩ := fibre_fubini (μ:=μ) (ν:=pairs R) (common_meas G G (4*p))
  rw [e,f,g,← integral_const_mul,← integral_const_mul (l^2),
    ← integral_add (a.const_mul _) b,← integral_const_mul]
  exact integral_mono (i.const_mul _) (((a.const_mul _).add b).const_mul _)
    (fun q => mixed (F.atParam q) (G.atParam q) R p hp hl)

theorem swap : (μ.prod (pairs R)).real (common F G p) =
    (μ.prod (pairs R)).real (common G F p) := by
  have h : MeasurePreserving (Prod.map (@id X) (@Prod.swap R3 R3))
      (μ.prod (pairs R)) (μ.prod (pairs R)) :=
    (MeasurePreserving.id μ).prod Measure.measurePreserving_swap
  rw [← h.measureReal_preimage (common_meas G F p).nullMeasurableSet]
  congr 1
  ext a
  simp only [common,close,mem_ofPred_eq,mem_preimage,Prod.map,id_eq,Prod.fst_swap,Prod.snd_swap]
  rw [dist_comm]
  tauto

theorem both_orders (hp : 0 < p) {l : ℝ} (hl : 0 ≤ l) :
    l * (μ.prod (pairs R)).real (common F G p ∪ common G F p) ≤
    8 * (l^2 * (μ.prod (pairs R)).real (common F F (4*p)) +
      (μ.prod (pairs R)).real (common G G (4*p))) := by
  apply le_trans (mul_le_mul_of_nonneg_left (measureReal_union_le ..) hl)
  rw [← swap F G R p μ,←two_mul,mul_left_comm,← mul_assoc 2]
  exact integrated F G R p μ hp hl

/-- The square-root comparison, with no non-degeneracy assumptions.
Useful when both velocities are restricted and one flight has an extra force. -/
theorem geometric_mean (hp : 0 < p) :
    (μ.prod (pairs R)).real (common F G p) ≤
    8 * Real.sqrt ((μ.prod (pairs R)).real (common F F (4*p)) *
      (μ.prod (pairs R)).real (common G G (4*p))) := by
  let a := (μ.prod (pairs R)).real (common F F (4*p))
  let b := (μ.prod (pairs R)).real (common G G (4*p))
  let c := (μ.prod (pairs R)).real (common F G p)
  have ha : 0 ≤ a := measureReal_nonneg
  have hb : 0 ≤ b := measureReal_nonneg
  have hc : 0 ≤ c := measureReal_nonneg
  have aux (l : ℝ) (hl : 0 ≤ l) : 2*l*c ≤ 8*(l^2*a + b) := integrated F G R p μ hp hl
  have h : c^2 ≤ 64*(a*b) := by
    rcases ha.eq_or_lt with e|h
    · have eq : c = 0 := by
        by_contra ne
        have u := aux ((4*b+1)/c) (by positivity)
        rw [mul_assoc 2,div_mul_cancel₀ _ ne,←e,mul_zero] at u
        linarith
      simp [eq,← e]
    have t := aux (c/(8*a)) (by positivity)
    field_simp at t
    nlinarith
  refine le_of_sq_le_sq ?_ (by positivity : 0 ≤ 8 * Real.sqrt (a*b))
  change c^2 ≤ (8 * Real.sqrt (a*b))^2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg ha hb)]
  norm_num
  exact h

end Returns.Overlap
end
end CoulombR12
