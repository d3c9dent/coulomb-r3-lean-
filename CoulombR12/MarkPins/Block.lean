import CoulombR12.MarkPins.Signal

/-! Conditional phase volume at a paired anchor. Both speed regimes of R12 launch:block. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MarkPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Returns Passages
open Initial (lag lag_pos ud Parent probe)
variable {n k : ℕ} {a T P Q p r R s t u d ψ L D C : ℝ} {F : FlowData a T}
    {J K K' E : Set PhasePoint} {x y z w : PhasePoint}
attribute [local irreducible] Density.move

/-- Inverse image of a measured translation at a fixed anchor time. -/
def child (F : FlowData a T) (u : ℝ) (z e : PhasePoint) :=
  F.toDensity.move u 0 (F.toDensity.move 0 u z + e)

lemma child_preserves (F : FlowData a T) (z : PhasePoint) (hu : u ∈ Icc 0 T) :
    MeasurePreserving (child F u z) volume volume :=
  (F.toDensity.move_preserves hu F.origin).comp
    ((measurePreserving_add_left volume (F.toDensity.move 0 u z).1).prod
      (measurePreserving_add_left volume (F.toDensity.move 0 u z).2))

lemma child_at (F : FlowData a T) (z e : PhasePoint) (hu : u ∈ Icc 0 T) :
    F.toDensity.move 0 u (child F u z e) = F.toDensity.move 0 u z + e :=
  F.toDensity.inverse_move hu F.origin _

lemma child_dist (F : FlowData a T) (z e : PhasePoint) (hu : u ∈ Icc 0 T) :
    dist (F.toDensity.move 0 u (child F u z e)) (F.toDensity.move 0 u z) = ‖e‖ := by
  rw [child_at F z e hu,dist_eq_norm,add_sub_cancel_left]

def block (F : FlowData a T) (J : Set PhasePoint) (P R u : ℝ) (z : PhasePoint) :=
  {e : PhasePoint | ‖e‖ ≤ R ∧ (R ≤ widen F P ∨ signal F J P (child F u z e) z)}

lemma block_sub (hu : u ∈ Icc 0 T) (f : widen F P < R) :
    block F J P R u z ⊆ child F u z ⁻¹'
      LaunchTest.marked F.toDensity (enlarged J P) z (lag F) (widen F P) R := by
  rintro e ⟨b,h⟩
  change child F u z e ∈ LaunchTest.marked F.toDensity (enlarged J P) z (lag F) (widen F P) R
  have v : signal F J P (child F u z e) z := h.resolve_left f.not_ge
  exact signal_marked (w:=child F u z e) (Q:=R) (z:=z) v hu ((child_dist F z e hu).trans_le b)

def first (F : FlowData a T) (P R : ℝ) :=
  LaunchTest.capConstant F.toDensity (lag F) * (widen F P)^2 * R^4

def fast (F : FlowData a T) (n : ℕ) (P R : ℝ) :=
  8*unitBallVolumeR3*(widen F P)^2*LaunchTest.speed F.toDensity R*LaunchTest.tolerance n /
    min (lag F/4) 1

lemma outer {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X} {C : ℝ}
    (f : μ S ≠ ⊤) (b : μ.real S ≤ C) : μ S ≤ ENNReal.ofReal C := by
  simpa only [measureReal_def,ENNReal.ofReal_toReal f] using ENNReal.ofReal_le_ofReal b

lemma block_ordinary (J : Set PhasePoint) (z : PhasePoint) (hu : u ∈ Icc 0 T)
    (pp : 0 < P) (rp : 0 < R) :
    volume (block F J P R u z) ≤ ENNReal.ofReal (first F P R) := by
  have wp := widen_pos F pp
  rcases le_or_gt R (widen F P) with b|b
  · let U := {w | dist (F.toDensity.move 0 u w) (F.toDensity.move 0 u z) ≤ R}
    have q : block F J P R u z ⊆ child F u z ⁻¹' U :=
      fun e m => (child_dist F z e hu).trans_le m.1
    obtain ⟨f,l⟩ := LaunchTest.slow_ball (P:=F.toDensity) (E:=U) (z:=z) (Initial.ends F)
      rp (fun _ e => ⟨u,hu,e⟩)
    apply (measure_mono q).trans (((child_preserves F z hu).measure_preimage_le U).trans (outer f _))
    apply l.trans
    rw [show R^6 = R^2*R^4 by ring,←mul_assoc]
    unfold first LaunchTest.capConstant
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right ..)
      (pow_le_pow_left₀ rp.le b _) (sq_nonneg _) (le_trans (by positivity) (le_max_right ..)))
      (by positivity)
  obtain ⟨f,l⟩ := LaunchTest.cap (P:=F.toDensity) (K:=enlarged J P) (z:=z)
    (lag_pos F) wp rp (Initial.ends F)
  exact (measure_mono (block_sub hu b)).trans
    (((child_preserves F z hu).measure_preimage_le _).trans (outer f l))

lemma block_improved (hu : u ∈ Icc 0 T) (pp : 0 < P) (b : widen F P < R)
    (h : J ⊆ K) (pr : Parent F K K' L D k n z) (g : reserve F P ≤ probe n) :
    volume (block F J P R u z) ≤ ENNReal.ofReal (fast F n P R) := by
  have wp := widen_pos F pp
  have l : growth F.toDensity*(2*widen F P)+widen F P ≤ probe n :=
    (le_add_of_nonneg_left pp.le).trans g
  obtain ⟨f,a⟩ := LaunchTest.improved (lag_pos F) wp (wp.trans b) (Initial.ends F) b.le
    (reserve_buffer h pr g pp) l pr.range pr.curve pr.passes
  have j : 0 < min (lag F/4) 1 := by positivity [lag_pos F]
  exact (measure_mono (block_sub hu b)).trans
    (((child_preserves F z hu).measure_preimage_le _).trans (outer f ((le_div_iff₀' j).mpr a)))

end
end CoulombR12.MarkPins
