import CoulombR12.Exceptional.Targets

/-! Closed limits of comparison intervals, including degenerate
intervals. The clamping argument uses no derivative of the target. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}
variable {z z' : PhasePoint} {x w : R3} {b : ℝ}
attribute [local irreducible] Density.move
variable {q₀ : Site} {J : Set ℝ}
variable {Y : Piece} {n m : ℕ} {Z₀ : Curve}
variable {F : Finset ℝ} {B : ListOf m} {q₁ : Site}

def clamp (B : Part) (s : ℝ) := max B.1 (min B.2.1 s)
lemma clamp_mem {B : Part} (e : B.1 ≤ B.2.1) (s : ℝ) : clamp B s ∈ spanI B :=
  ⟨le_max_left ..,max_le e (min_le_left ..)⟩
lemma clamp_eq {B : Part} (e : s ∈ spanI B) : clamp B s = s := by
  rw [clamp,min_eq_right e.2,max_eq_right e.1]

def fitsPart (P : Density T) (D p : ℝ) (Z : Curve) (B : Part) : Prop :=
  (0 ≤ B.1 ∧ B.1 ≤ B.2.1 ∧ B.2.1 ≤ T) ∧ Approx P D p (part Z B) (spanI B)

theorem fitsPart_closed {X : Type*} [TopologicalSpace X] (P : Density T) (dn : 0 ≤ D) (p : ℝ)
    {Z : X → Curve} {B : X → Part} (z : Continuous Z) (b : Continuous B) :
    IsClosed {x | fitsPart P D p (Z x) (B x)} := by
  let F (s : ℝ) (x : X) := clamp (B x) s
  let G (s : ℝ) (x : X) := residual P (part (Z x) (B x)) (F s x)
  have c (s : ℝ) : Continuous (F s) := b.fst.max (b.snd.fst.min continuous_const)
  have g (s : ℝ) : Continuous (G s) :=
    (z.eval (c s)).sub (P.move_cont (continuous_const (y:=(0:ℝ))) (c s) b.snd.snd).fst
  have e : {x | fitsPart P D p (Z x) (B x)} =
      {x | (0 ≤ (B x).1 ∧ (B x).1 ≤ (B x).2.1 ∧ (B x).2.1 ≤ T) ∧
        part (Z x) (B x) ∈ pieces D ∧ (∀ s, ‖G s x‖ ≤ D*p^(0.45:ℝ)) ∧
        ∀ s t, ‖G t x - G s x‖ ≤ D*p^(0.45:ℝ)*|F t x-F s x|} := by
    ext x
    constructor
    · rintro ⟨h,u⟩
      exact ⟨h,u.bounds,fun s => (dist_eq_norm ..).symm.trans_le
        (u.near _ (clamp_mem h.2.1 s)),
        fun s t => u.error _ (clamp_mem h.2.1 s) _ (clamp_mem h.2.1 t)⟩
    rintro ⟨h,u,n,q⟩
    refine ⟨h,u,fun t ht => ?_,fun s hs t ht => ?_⟩
    · have a := n t
      unfold G F at a
      rw [clamp_eq ht] at a
      rw [dist_eq_norm]
      exact a
    have a := q s t
    unfold G F at a
    rwa [clamp_eq hs,clamp_eq ht] at a
  rw [e]
  simp only [ofPred_and]
  exact ((isClosed_le continuous_const b.fst).inter
    ((isClosed_le b.fst b.snd.fst).inter (isClosed_le b.snd.fst continuous_const))).inter
    (((pieces_compact dn).isClosed.preimage (b.snd.snd.prodMk z)).inter
    ((for_all fun s => isClosed_le (g s).norm continuous_const).inter
      (for_all fun s => for_all fun t => isClosed_le ((g t).sub (g s)).norm
        (continuous_const.mul ((c t).sub (c s)).abs))))

theorem gap_closed (T A : ℝ) (m : ℕ) : IsClosed {B : ListOf m | (times T).real (omitted B) ≤ A} := by
  let H := {y : ListOf m × ℝ | y.2 ∈ Icc 0 T ∧ y.2 ∈ ⋃ i, spanI (y.1 i)}
  have c : IsClosed H := by
    unfold H
    rw [ofPred_and]
    apply (isClosed_Icc.preimage continuous_snd).inter
    simp only [mem_iUnion,ofPred_exists]
    apply isClosed_iUnion_of_finite
    intro i
    have f := (continuous_apply (A:=fun _ : Fin m => Part) i).comp
      (show Continuous (fun y : ListOf m × ℝ => y.1) from continuous_fst)
    exact (isClosed_le f.fst continuous_snd).inter (isClosed_le continuous_snd f.snd.fst)
  have g := closed_section (times T) (isCompact_Icc (a:=(0:ℝ)) (b:=T)) c (fun _ hx => hx.1)
    ((times T).real univ-A)
  have eq : {B : ListOf m | (times T).real (omitted B) ≤ A} =
      {B | (times T).real univ-A ≤ (times T).real (Prod.mk B ⁻¹' H)} := by
    ext B
    have a := MeasurableSet.iUnion fun i => (span_closed (B i)).measurableSet
    have b : (times T).real (Prod.mk B ⁻¹' H) = (times T).real (⋃ i,spanI (B i)) := by
      have e : Prod.mk B ⁻¹' H = Icc 0 T ∩ (⋃ i,spanI (B i)) := rfl
      rw [e,times,measureReal_restrict_apply (measurableSet_Icc.inter a),
        measureReal_restrict_apply a,inter_assoc,inter_eq_right.mpr inter_subset_right]
    simp only [mem_ofPred_eq,omitted,measureReal_compl a,b]
    constructor <;> intro x <;> linarith
  rwa [eq]

theorem target_closed (P : Density T) (dn : 0 ≤ D) (p : ℝ) (m : ℕ) :
    IsClosed {Z | ∃ B : ListOf m, Covers P D p Z B} := by
  let B₀ := Icc 0 T ×ˢ Icc 0 T ×ˢ closedBall (0:PhasePoint) D
  let S := {B : ListOf m | ∀ i, B i ∈ B₀}
  have k : IsCompact S := isCompact_pi_infinite fun _ =>
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  let H := {y : Curve × ListOf m | (times T).real (omitted y.2) ≤ D*p^(0.45:ℝ) ∧
    ∀ i, fitsPart P D p y.1 (y.2 i)}
  have h : IsClosed H := by
    exact ((gap_closed T (D*p^(0.45:ℝ)) m).preimage continuous_snd).inter
      (for_all fun i => fitsPart_closed P dn p continuous_fst ((continuous_apply i).comp continuous_snd))
  have e : {Z | ∃ B : ListOf m, Covers P D p Z B} = {Z | ∃ B ∈ S, (Z,B) ∈ H} := by
    ext Z
    constructor
    · rintro ⟨B,u⟩
      refine ⟨B,?_,u.time,fun i => ⟨u.dates i,u.approx i⟩⟩
      intro i
      obtain ⟨a,b,c⟩ := u.dates i
      exact ⟨⟨a,b.trans c⟩,⟨a.trans b,c⟩,(u.approx i).bounds.1⟩
    rintro ⟨B,_,q,v⟩
    exact ⟨B,q,fun i => (v i).1,fun i => (v i).2⟩
  rw [e]
  exact project k h

theorem good_compact (P : Density T) (dn : 0 ≤ D) (p : ℝ) (n : ℕ) :
    IsCompact (good P D p n) := by
  have e : good P D p n = ⋃ m ∈ Iic n, (curves D ∩ {Z | ∃ B : ListOf m, Covers P D p Z B}) := by
    ext Z
    exact ⟨fun ⟨a,m,b,c⟩ => mem_iUnion₂.mpr ⟨m,b,a,c⟩,fun e => by
      obtain ⟨m,b,a,c⟩ := mem_iUnion₂.mp e
      exact ⟨a,m,b,c⟩⟩
  rw [e]
  exact (finite_Iic n).isCompact_biUnion fun m _ =>
    (curves_compact dn).inter_right (target_closed P dn p m)

end Exceptional
end
end CoulombR12
