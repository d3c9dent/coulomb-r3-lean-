import CoulombR12.Exceptional.Compact

/-! Closed low-minor witnesses. For an individual witness, approximation
is tested at its own time only. This enlargement suffices for overlap
and avoids a choice of comparison intervals in the projection. -/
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

abbrev Piece := PhasePoint × Curve
def pieces (D : ℝ) := closedBall (0:PhasePoint) D ×ˢ curves D

theorem pieces_compact (dn : 0 ≤ D) : IsCompact (pieces D) :=
  (isCompact_closedBall _ _).prod (curves_compact dn)

def jump (P : Density T) (l : Launch) (v : R3) (y : PhasePoint) (t : ℝ) :=
  (P.move l.1 t (l.2,v)).2 - (P.move 0 t y).2

def sight (P : Density T) (K : Set PhasePoint) (R d D p : ℝ)
    (q : Site) (Y : Piece) (v : R3) (t : ℝ) : Prop :=
  ‖v‖ ≤ R ∧ (t,v) ∈ close P K q.1 Y.2 d p ∧
  dist (Y.2 t) (P.move 0 t Y.1).1 ≤ D*p^(0.45:ℝ) ∧
  p^(0.001:ℝ) ≤ ‖jump P q.1 v Y.1 t‖ ∧
  Flat (blockB P q.1.1 t (q.1.2,v)) (blockA P q.1.1 t (q.1.2,v) (q.2-v))
    (jump P q.1 v Y.1 t) (p^(0.431:ℝ))

def candidates (P : Density T) (K : Set PhasePoint) (R d D p : ℝ)
    (J : Set ℝ) (q : Site) (Y : Piece) :=
  {v | ∃ t ∈ Icc 0 T ∩ J, sight P K R d D p q Y v t}

def contenders (P : Density T) (K : Set PhasePoint) (R d D p : ℝ) (J : Set ℝ) :=
  {q : Site | q.1.1 ∈ Icc 0 T ∧ ‖q.2‖ ≤ R ∧
    ∃ Y ∈ pieces D, p^(0.000025:ℝ) ≤ (velocities R).real (candidates P K R d D p J q Y)}

section
variable {X : Type*} [TopologicalSpace X]

lemma jump_cont (P : Density T) {l : X → Launch} {v : X → R3} {y : X → PhasePoint}
    {t : X → ℝ} (hl : Continuous l) (hv : Continuous v) (hy : Continuous y) (ht : Continuous t) :
    Continuous fun x => jump P (l x) (v x) (y x) (t x) :=
  (P.move_cont hl.fst ht (hl.snd.prodMk hv)).snd.sub
    (P.move_cont continuous_const ht hy).snd

lemma minor_cont (f : R3 →L[ℝ] ℝ) {j y : X → R3} (hj : Continuous j) (hy : Continuous y) :
    Continuous fun x => minor f (j x) (y x) :=
  ((f.continuous.comp hj).smul hy).sub ((f.continuous.comp hy).smul hj)

lemma flat_closed {B : X → R3 →L[ℝ] R3} {j y : X → R3} (hj : Continuous j)
    (hy : Continuous y) (hb : ∀ i, Continuous fun x => B x (axis i)) (r : ℝ) :
    IsClosed {x | Flat (B x) (y x) (j x) r} := by
  unfold Flat
  refine for_all fun f => for_all fun _ => ?_
  rw [ofPred_and]
  exact (for_all fun i => isClosed_le (minor_cont f hj (hb i)).norm continuous_const).inter
    (isClosed_le (minor_cont f hj hy).norm continuous_const)

lemma sight_closed (P : Density T) (h : 0 ≤ T) (k : IsClosed K) (R d D p : ℝ)
    {q : X → Site} {Y : X → Piece} {v : X → R3} {t : X → ℝ}
    (cq : Continuous q) (cy : Continuous Y) (cv : Continuous v) (ct : Continuous t) :
    IsClosed {x | sight P K R d D p (q x) (Y x) (v x) (t x)} := by
  have a := jump_cont P cq.fst cv cy.fst ct
  have b := blockA_cont P h cq.fst.fst ct (cq.fst.snd.prodMk cv) (cq.snd.sub cv)
  have y := cy.snd.eval ct
  have c := (pos_cont P (cq.fst.prodMk ct) cv).dist y
  have e := y.dist (P.move_cont (continuous_const (y:=(0:ℝ))) ct cy.fst).fst
  have i : IsClosed {x | (t x,v x) ∈ close P K (q x).1 (Y x).2 d p} := by
    unfold close
    simp only [ofPred_and]
    exact (k.preimage (pre_cont P cq.fst cv)).inter
      ((isClosed_le continuous_const (ct.sub cq.fst.fst).abs).inter (isClosed_le c continuous_const))
  unfold sight
  simp only [ofPred_and]
  exact (isClosed_le cv.norm continuous_const).inter (i.inter
    ((isClosed_le e continuous_const).inter ((isClosed_le continuous_const a.norm).inter
      (flat_closed a b (fun i => blockB_cont P h cq.fst.fst ct
        (cq.fst.snd.prodMk cv) (continuous_const (y:=axis i))) _))))

theorem candidates_closed (P : Density T) (h : 0 ≤ T) (k : IsClosed K) (R d D p : ℝ)
    (j : IsClosed J) {q : X → Site} {Y : X → Piece} {v : X → R3}
    (cq : Continuous q) (cy : Continuous Y) (cv : Continuous v) :
    IsClosed {x | v x ∈ candidates P K R d D p J (q x) (Y x)} := by
  apply project (isCompact_Icc.inter_right j)
    (sight_closed P h k R d D p (cq.comp continuous_fst) (cy.comp continuous_fst)
      (cv.comp continuous_fst) continuous_snd)
end

theorem contenders_closed (P : Density T) (h : 0 ≤ T) (k : IsClosed K) (R d p : ℝ)
    (dn : 0 ≤ D) (j : IsClosed J) :
    IsClosed (contenders P K R d D p J) := by
  let E := {e : (Site × Piece) × R3 | e.2 ∈ candidates P K R d D p J e.1.1 e.1.2}
  have m : IsClosed E := candidates_closed P h k R d D p j
    continuous_fst.fst continuous_fst.snd continuous_snd
  have g : ∀ z ∈ E, z.2 ∈ closedBall (0:R3) R := by
    rintro z ⟨t,_,m⟩
    exact mem_closedBall_zero_iff.mpr m.1
  have b := closed_section (velocities R) (isCompact_closedBall _ _) m g (p^(0.000025:ℝ))
  exact (isClosed_Icc.preimage continuous_fst.fst).inter
    ((isClosed_le continuous_snd.norm continuous_const).inter (project (pieces_compact dn) b))

end Exceptional
end
end CoulombR12
