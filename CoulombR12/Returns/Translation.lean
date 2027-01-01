import CoulombR12.Returns.Stability
import CoulombR12.Returns.Cross
import CoulombR12.Returns.Pair
import CoulombR12.Units.Domain

/-! The launch displacement is allowed to be any bounded measurable function
of launch time. Its absolute position is integrated only once. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Returns
variable {T R s t u a d p q r A c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

open CoulombR12.Units (domain tests_domain domain_meas)
open Overlap (Family common common_meas geometric_mean)

structure Offset (D : ℝ) where
  value : ℝ → R3
  meas : Measurable value
  bound : ∀ s, ‖value s‖ ≤ D

variable {D : ℝ}
namespace Offset
def zero (nn : 0 ≤ D) : Offset D := ⟨fun _ => 0,measurable_const,by simpa⟩
def fixed (z : R3) (h : ‖z‖ ≤ D) : Offset D := ⟨fun _ => z,measurable_const,fun _ => h⟩

def shift (b : Offset D) (a : Test) : Test :=
  (((a.1.1.1,a.1.1.2+b.value a.1.1.1),a.1.2),a.2)

theorem shift_preserving (b : Offset D) :
    MeasurePreserving b.shift volume volume := by
  have h : MeasurePreserving (fun l : Launch => (l.1,l.2+b.value l.1)) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g:=fun s x => x + b.value s)
      (measurable_snd.add (b.meas.comp measurable_fst))
      (Eventually.of_forall fun s => (measurePreserving_add_right volume (b.value s)).map_eq)
  exact (h.prod (MeasurePreserving.id (volume : Measure ℝ))).prod
    (MeasurePreserving.id (volume : Measure Pair))

theorem shift_maps (b : Offset D) (h : 0 ≤ D) :
    MapsTo b.shift (domain T R d) (domain T (R+D) d) := by
  rintro ⟨⟨⟨s,x⟩,t⟩,v,w⟩ ⟨⟨a,⟨hs,hx⟩,ht⟩,hv,hw⟩
  refine ⟨⟨a,⟨hs,mem_ball_zero_iff.mpr ?_⟩,ht⟩,
    ball_subset_ball (le_add_of_nonneg_right h) hv,ball_subset_ball (le_add_of_nonneg_right h) hw⟩
  exact (norm_add_le x (b.value s)).trans_lt
    (add_lt_add_of_lt_of_le (mem_ball_zero_iff.mp hx) (b.bound _))

end Offset

/-- Volume comparison also for admitting sets for which only inclusion is known. -/
theorem shift_volume (b : Offset D) (h : 0 ≤ D) {A B : Set Test}
    (ma : MeasurableSet A) (mb : MeasurableSet B)
    (g : MapsTo b.shift (A ∩ domain T R d) B) :
    (tests T R d).real A ≤ (tests T (R+D) d).real B := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [tests_domain,tests_domain,Measure.restrict_apply ma,Measure.restrict_apply mb,
    ← b.shift_preserving.measure_preimage (mb.inter (domain_meas ..)).nullMeasurableSet]
  exact measure_mono fun _ e => ⟨g e,b.shift_maps h e.2⟩

attribute [local irreducible] Force.go

theorem meas_go {X : Type*} [MeasurableSpace X] (P : Density T) (H : Force T)
    {a b : X → ℝ} {z : X → PhasePoint} (ha : Measurable a) (hb : Measurable b)
    (hz : Measurable z) : Measurable fun x => H.go P (a x) (b x) (z x) := by
  have j : Continuous (fun x : (ℝ × ℝ) × PhasePoint => H.go P x.1.1 x.1.2 x.2) :=
    H.continuous_go P continuous_fst.fst continuous_fst.snd continuous_snd
  exact j.measurable.comp ((ha.prodMk hb).prodMk hz)

def launchPhase (b : Offset D) (x : Observation × R3) :=
  (x.1.1.2+b.value x.1.1.1,x.2)

theorem launchPhase_meas (b : Offset D) : Measurable (launchPhase b) :=
  (measurable_fst.fst.snd.add (b.meas.comp measurable_fst.fst.fst)).prodMk measurable_snd

def flight (P : Density T) (H : Force T) (b : Offset D) (m : MeasurableSet K) :
    Family Observation where
  domain := (fun x : Observation × R3 => H.go P x.1.1.1 0 (launchPhase b x)) ⁻¹' K
  measurable := m.preimage (meas_go P H measurable_fst.fst.fst
    (measurable_const (a:=(0:ℝ))) (launchPhase_meas b))
  target x := (H.go P x.1.1.1 x.1.2 (launchPhase b x)).1
  map := (meas_go P H measurable_fst.fst.fst measurable_fst.snd (launchPhase_meas b)).fst

theorem flight_square {L : Set PhasePoint} (P : Density T) (H : Force T) (b : Offset D)
    (h : 0 ≤ D) (m : MeasurableSet K) (l : MeasurableSet L)
    (sub : tube K (H.cost * growth P) ⊆ L) (r : ℝ) :
    (tests T R d).real (common (flight P H b m) (flight P H b m) r) ≤
      (tests T (R+D) d).real (restricted P L (r+2*H.cost*growth P)) := by
  refine shift_volume b h (common_meas ..) (restricted_meas P l _) ?_
  rintro ⟨⟨⟨s,x⟩,t⟩,v,w⟩ ⟨⟨a,u,y⟩,g⟩
  have hs : s ∈ Icc 0 T := g.1.2.1.1
  have ht : t ∈ Icc 0 T := g.1.2.2
  have h0 := left_mem_Icc.mpr (hs.1.trans hs.2)
  let z := (x+b.value s,v)
  let z' := (x+b.value s,w)
  have at0 (q : PhasePoint) : dist (P.move s 0 q) (H.go P s 0 q) ≤ H.cost*growth P := by
    rw [dist_comm]; exact H.stability P hs h0 q
  refine ⟨?_,sub ⟨_,u,at0 z⟩,sub ⟨_,y,at0 z'⟩⟩
  have aux (q : PhasePoint) : dist (H.go P s t q).1 (P.move s t q).1 ≤ H.cost*growth P :=
    (le_max_left ..).trans (H.stability P hs ht q)
  change dist (P.move s t z).1 (P.move s t z').1 ≤ _
  change dist (H.go P s t z).1 (H.go P s t z').1 ≤ r at a
  refine (dist_triangle4 _ (H.go P s t z).1 (H.go P s t z').1 _).trans ?_
  rw [dist_comm _ (H.go P s t z).1]
  linarith [aux z,aux z']

end Returns
end
end CoulombR12
