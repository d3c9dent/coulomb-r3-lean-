import CoulombR12.Exceptional.Weighted
import CoulombR12.Exceptional.CompactClass

/-! The observation interval is fixed. Only the launch date is cut off
at the prefix. The event is defined on time and velocity jointly. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace LaunchTest
open Returns Exceptional
variable {T R s t u a d p q r A c η δ L C D b : ℝ} {P : Density T} {K K' : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {Z X Y : Curve} {n m : ℕ} {z : PhasePoint}
attribute [local irreducible] Density.move


def event (P : Density T) (K : Set PhasePoint) (d p s : ℝ) (X Z : Curve) :=
  {e : Launch | e.1 ∈ Icc 0 T ∧ e.1 ≤ s ∧ e.2 ∈ contacts P K (e.1,X e.1) Z d p (Icc 0 T)}

def law (P : Density T) (L : ℝ) := launches T (domainSize P L)
instance finite (P : Density T) (L : ℝ) : IsFiniteMeasure (law P L) := by
  unfold law
  infer_instance

def reg (P : Density T) (K : Set PhasePoint) (L d p s : ℝ) (X Z : Curve) :=
  (law P L).real (event P K d p s X Z)

structure Range (K : Set PhasePoint) (L : ℝ) : Prop where
  closed : IsClosed K
  nn : 0 ≤ L
  bound : ∀ z ∈ K, ‖z‖ ≤ L

theorem support (P : Density T) (k : Range K L) (d p s : ℝ) (X Z : Curve) :
    event P K d p s X Z ⊆ Icc 0 T ×ˢ ball (0:R3) (domainSize P L) := by
  rintro ⟨a,v⟩ ⟨ha,_,t,_,_,i,_⟩
  have o := left_mem_Icc.mpr (ha.1.trans ha.2)
  let w := pre P (a,X a) v
  have e := P.speed o ha ((norm_snd_le _).trans (k.bound w i))
  have eq : P.move 0 a w = (X a,v) := P.inverse_move ha o _
  rw [eq] at e
  exact ⟨ha,mem_ball_zero_iff.mpr (e.trans_lt (domain_speed P (ha.1.trans ha.2) k.nn))⟩

section
variable {B : Type*} [TopologicalSpace B] {F G : B → Curve} {S : B → ℝ}

theorem event_closed (P : Density T) (k : IsClosed K) (d p : ℝ)
    (x : Continuous F) (y : Continuous G) (g : Continuous S) :
    IsClosed {e : B × Launch | e.2 ∈ event P K d p (S e.1) (F e.1) (G e.1)} := by
  let l (e : (B × Launch) × ℝ) := (e.1.2.1,F e.1.1 e.1.2.1)
  have h : Continuous l :=
    continuous_fst.snd.fst.prodMk ((x.comp continuous_fst.fst).eval continuous_fst.snd.fst)
  have v : IsClosed {e : (B × Launch) × ℝ | e.2 ∈ Icc 0 T ∧
      (e.2,e.1.2.2) ∈ Exceptional.close P K (l e) (G e.1.1) d p} := by
    unfold Exceptional.close
    simp only [ofPred_and]
    exact (isClosed_Icc.preimage continuous_snd).inter
      ((k.preimage (pre_cont P h continuous_fst.snd.snd)).inter
        ((isClosed_le continuous_const (continuous_snd.sub h.fst).abs).inter
        (isClosed_le ((pos_cont P (h.prodMk continuous_snd) continuous_fst.snd.snd).dist
          ((y.comp continuous_fst.fst).eval continuous_snd)) continuous_const)))
  have j := project (F:=Icc 0 T) isCompact_Icc v
  simp only [event,contacts,mem_ofPred_eq,ofPred_and]
  exact (isClosed_Icc.preimage continuous_snd.fst).inter
    ((isClosed_le continuous_snd.fst (g.comp continuous_fst)).inter j)

theorem reg_usc (P : Density T) (k : Range K L) (d p : ℝ)
    (x : Continuous F) (y : Continuous G) (g : Continuous S) :
    UpperSemicontinuous fun e => reg P K L d p (S e) (F e) (G e) := by
  refine upperSemicontinuous_iff_isClosed_preimage.mpr ?_
  intro A
  have b := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).prod (isCompact_closedBall (0:R3) (domainSize P L))
  apply closed_section (law P L) b (event_closed P k.closed d p x y g) _ A
  intro e h
  have u := support P k d p (S e.1) (F e.1) (G e.1) h
  exact ⟨u.1,ball_subset_closedBall u.2⟩

end

theorem event_meas (P : Density T) (k : IsClosed K) (d p s : ℝ) (X Z : Curve) :
    MeasurableSet (event P K d p s X Z) := by
  have h := event_closed (B:=Unit) P k d p (continuous_const (y:=X)) (continuous_const (y:=Z))
    (continuous_const (y:=s))
  exact (h.preimage ((continuous_const (y:=())).prodMk continuous_id)).measurableSet

theorem integral (P : Density T) (k : Range K L) (d p : ℝ) (hs : s ∈ Icc 0 T) (X Z : Curve) :
    reg P K L d p s X Z =
      ∫ a in Icc 0 s, volume.real (contacts P K (a,X a) Z d p (Icc 0 T)) := by
  have m := event_meas P k.closed d p s X Z
  obtain ⟨_,e⟩ := fibre_fubini (μ:=times T) (ν:=velocities (domainSize P L)) m
  rw [reg,law,launches,e,times]
  have j : ∫ a in Icc 0 T, fibre (velocities (domainSize P L)) (event P K d p s X Z) a =
        ∫ a in Icc 0 s, fibre (velocities (domainSize P L)) (event P K d p s X Z) a := by
    rw [←integral_indicator measurableSet_Icc,←integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    refine Eventually.of_forall fun a => ?_
    by_cases h : a ∈ Icc 0 s
    · rw [indicator_of_mem h,indicator_of_mem (Icc_subset_Icc le_rfl hs.2 h)]
    have w : Prod.mk a ⁻¹' event P K d p s X Z = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun _ y => h ⟨y.1.1,y.2.1⟩
    simp [h,fibre,w]
  rw [j]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
  have b : a ∈ Icc 0 T := Icc_subset_Icc le_rfl hs.2 ha
  let H := contacts P K (a,X a) Z d p (Icc 0 T)
  have eq : Prod.mk a ⁻¹' event P K d p s X Z = H :=
    Set.ext fun _ => ⟨fun i => i.2.2,fun i => ⟨b,ha.2,i⟩⟩
  have j : H ⊆ ball (0:R3) (domainSize P L) :=
    fun v hv => (support P k d p s X Z (show (a,v) ∈ event P K d p s X Z from ⟨b,ha.2,hv⟩)).2
  rw [fibre,eq,velocities,measureReal_def,Measure.restrict_apply' measurableSet_ball,inter_eq_left.mpr j]
  rfl

end LaunchTest
end
end CoulombR12
