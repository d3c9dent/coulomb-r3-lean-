import CoulombR12.DatedForce.Visit
import CoulombR12.KeplerVolume.Joint

/-! Recover both absolute phases, transport to time zero and fold the measuring date. The two signs cost at most two. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DatedForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Returns (Force Weights Threshold growth growth_pos growth_one Buffered)
open Returns.Chart (Twin gap gap_move record record_of_hit record_meas record_finite one_extra_dates)
attribute [local irreducible] Density.move Force.go
variable {a T D R r s t u q p Q M C d B τ c : ℝ}
    {n : ℕ} {P : Density T} {H G : Force T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {z : Twin} {F : FlowData a T}

open KeplerVolume (Sample unshear unshear_vol clock)
open TreeVolume (pre)

def arrange (o : Bool) (y : Twin) : Twin :=
  if o then (y.2,y.1) else y

lemma arrange_vol (o : Bool) : MeasurePreserving (arrange o) volume volume := by
  cases o
  · exact MeasurePreserving.id _
  exact Measure.measurePreserving_swap

def phases (o : Bool) (x : Sample) := arrange o (x.1,x.1+(pre x.2).2)

def unpack (o : Bool) (x : Sample) := (x.2.1,phases o x)

lemma unpack_vol (o : Bool) : MeasurePreserving (unpack o) volume volume := by
  have l (x : PhasePoint) : MeasurePreserving (fun y : PhasePoint => x+y) volume volume :=
    (measurePreserving_add_left volume x.1).prod (measurePreserving_add_left volume x.2)
  have a : MeasurePreserving (fun z : Twin => (z.1,z.1+z.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure PhasePoint)).skew_product
      (g:=fun x y => x+y) (by unfold uncurry;fun_prop)
      (Eventually.of_forall fun x => (l x).map_eq)
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod ((arrange_vol o).comp a)).comp
    ((Returns.Chart.switch PhasePoint ℝ PhasePoint).comp unshear_vol)

def launch (P : Density T) (H : Force T) (s : ℝ) (z : Twin) : Twin :=
  (H.go P (clock T s) 0 z.1,P.move (clock T s) 0 z.2)

lemma launch_meas (P : Density T) (H : Force T) :
    Measurable (uncurry (launch P H)) := by
  have a : Continuous (fun x : ℝ × Twin => clock T x.1) :=
    continuous_const.min (continuous_fst.max continuous_const)
  exact ((H.continuous_go P a continuous_const continuous_snd.fst).prodMk
    (P.move_cont a continuous_const continuous_snd.snd)).measurable

lemma launch_vol (tn : 0 ≤ T) (P : Density T) (H : Force T) (s : ℝ) :
    MeasurePreserving (launch P H s) volume volume := by
  have d : clock T s ∈ Icc 0 T := ⟨le_min tn (le_max_right ..),min_le_left ..⟩
  exact (H.preserves P d (left_mem_Icc.mpr tn)).prod
    (P.move_preserves d (left_mem_Icc.mpr tn))

def data (P : Density T) (H : Force T) (o : Bool) (x : Sample) :=
  launch P H x.2.1 (phases o x)

lemma data_vol (tn : 0 ≤ T) (P : Density T) (H : Force T) (o : Bool) :
    MeasurePreserving (fun x : Sample => (data P H o x,x.2.1)) volume volume :=
  Measure.measurePreserving_swap.comp
    (((MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g:=launch P H) (launch_meas P H)
      (Eventually.of_forall fun s => (launch_vol tn P H s).map_eq)).comp (unpack_vol o))

lemma folded (tn : 0 ≤ T) (P : Density T) (H : Force T) (o : Bool)
    {E : Set Sample} {J : Set (Twin × ℝ)}
    (h : ∀ x ∈ E, (data P H o x,|x.2.1|) ∈ J) :
    volume E ≤ 2 * volume J := by
  let g := fun x : Sample => (data P H o x,x.2.1)
  let u := fun x : Twin × ℝ => (x.1,-x.2)
  have m : MeasurePreserving u volume volume :=
    (MeasurePreserving.id (volume : Measure Twin)).prod (Measure.measurePreserving_neg volume)
  have l : E ⊆ (g ⁻¹' J) ∪ ((u ∘ g) ⁻¹' J) := by
    intro x hx
    have t := h x hx
    rcases le_total 0 x.2.1 with p|p
    · rw [abs_of_nonneg p] at t
      exact Or.inl t
    rw [abs_of_nonpos p] at t
    exact Or.inr t
  have k := data_vol tn P H o
  rw [two_mul]
  exact (measure_mono l).trans ((measure_union_le ..).trans (add_le_add
    (k.measure_preimage_le _) ((m.comp k).measure_preimage_le _)))

end
end CoulombR12.DatedForce
