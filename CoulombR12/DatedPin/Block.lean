import CoulombR12.DatedPin.Change
import CoulombR12.Returns.Visits

/-! The last paired measurement may be integrated together with its absolute parent phase. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DatedPin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Returns.Chart Returns.Overlap
variable {T R d p Q B c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {n : ℕ}

open CoulombR3.Section2.Background MarkPins
variable {a s t u C D M r : ℝ} {F : FlowData a T} {z e x y : PhasePoint} {J : Set PhasePoint}
attribute [local irreducible] Density.move

variable {S : Set Twin}

def rebase (F : FlowData a T) (u : ℝ) (x : Twin) : Twin := (child F u x.1 x.2,x.1)

theorem rebase_preserves (F : FlowData a T) (hu : u ∈ Icc 0 T) :
    MeasurePreserving (rebase F u) volume volume := by
  have f : Measurable (fun x : Twin => child F u x.1 x.2) := by
    exact (F.toDensity.move_cont continuous_const continuous_const
      ((F.toDensity.move_cont continuous_const continuous_const continuous_fst).add
        continuous_snd)).measurable
  have g : MeasurePreserving (fun x : Twin => (x.1,child F u x.1 x.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure PhasePoint)).skew_product
      (g:=child F u) f (Eventually.of_forall fun z => (child_preserves F z hu).map_eq)
  exact Measure.measurePreserving_swap.comp g

def Block (F : FlowData a T) (J : Set PhasePoint) (p Q C u : ℝ) (z e : PhasePoint) :=
  z ∈ enlarged J p ∧ ‖e‖ ≤ C*Q ∧ (p < Q → signal F J p (child F u z e) z)

theorem block_fast (hu : u ∈ Icc 0 T) (a : p < Q) (o : enlarged J p ⊆ K)
    (h : ∀ x ∈ S, Block F J p Q C u x.1 x.2) :
    volume S ≤ volume (visitsTwo F.toDensity 0 K (Initial.lag F) (widen F p) (widen F p) (C*Q)) := by
  apply le_trans _ ((rebase_preserves F hu).measure_preimage_le _)
  apply measure_mono
  intro x hx
  obtain ⟨_,b,j⟩ := h x hx
  obtain ⟨l,r,w,z⟩ := signal_marked (j a) hu ((child_dist F x.1 x.2 hu).trans_le b)
  exact ⟨o l,o r,w,z⟩

def slowCost (F : FlowData a T) (D C : ℝ) :=
  volume.real (closedBall (0:PhasePoint) D) * ((2*growth F.toDensity)^6*unitBallVolumeR3^2*C^6)

theorem block_slow (cp : 0 < C) (qp : 0 < Q) (a : Q ≤ p)
    (o : enlarged J p ⊆ closedBall 0 D) (h : ∀ x ∈ S, Block F J p Q C u x.1 x.2) :
    volume S ≤ ENNReal.ofReal (slowCost F D C * Q^2 * p^4) := by
  let V := closedBall (0:PhasePoint) D
  let L := closedBall (0:PhasePoint) (C*Q)
  have sub : S ⊆ V ×ˢ L := fun x hx =>
    ⟨o (h x hx).1,mem_closedBall_zero_iff.mpr (h x hx).2.1⟩
  obtain ⟨f,g⟩ := LaunchTest.slow_ball (P:=F.toDensity) (z:=0) (E:=L) (Initial.ends F)
    (mul_pos cp qp) (fun w hw => ⟨0,F.origin,by
      rw [F.toDensity.move_self F.origin,F.toDensity.move_self F.origin,dist_zero_right]
      exact mem_closedBall_zero_iff.mp hw⟩)
  apply (measure_mono sub).trans
  change (volume.prod (volume : Measure PhasePoint)) (V ×ˢ L) ≤ _
  rw [Measure.prod_prod]
  have k : volume V = ENNReal.ofReal (volume.real V) :=
    (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  rw [k]
  apply (mul_le_mul_right (MarkPins.outer f g) _).trans
  rw [←ENNReal.ofReal_mul measureReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = slowCost F D C * Q^2 * Q^4 := by unfold slowCost V; ring
    _ ≤ _ := by unfold slowCost; gcongr

end
end CoulombR12.DatedPin
