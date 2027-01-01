import CoulombR12.Rectangular.Form

/-! Closed sections for the shared-velocity estimate. The comparison path may vary with the candidate launch velocity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Rectangular
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
open Exceptional Returns
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {D : ℝ} {l : Launch} {Z : ℝ → R3} {I J : Set ℝ} {S₀ : Set R3}
  {K : Set PhasePoint} {Y Y' : Piece} {j j' u₁ u₂ : R3} {e : Site}

def smallHit (P : Density T) (K : Set PhasePoint) (R d D p : ℝ)
    (q : Site) (Y : Piece) (v : R3) (t : ℝ) : Prop :=
  ‖v‖ ≤ R ∧ (t,v) ∈ close P K q.1 Y.2 d p ∧
  dist (Y.2 t) (P.move 0 t Y.1).1 ≤ D*p^(0.45:ℝ) ∧
  p^(0.001:ℝ) ≤ ‖jump P q.1 v Y.1 t‖ ∧
  sigma (matrix P q v Y.1 t) 1 ≤ p^(0.43:ℝ)

def hits (P : Density T) (K : Set PhasePoint) (R d D p : ℝ)
    (J : Set ℝ) (q : Site) (Y : Piece) :=
  {v | ∃ t ∈ Icc 0 T ∩ J, smallHit P K R d D p q Y v t}

def crowd (P : Density T) (K : Set PhasePoint) (R d D p : ℝ) (J : Set ℝ) :=
  {q : Site | q.1.1 ∈ Icc 0 T ∧ ‖q.2‖ ≤ R ∧
    ∃ Y ∈ pieces D, p^(0.000025:ℝ) ≤ (velocities R).real (hits P K R d D p J q Y)}

section
variable {X : Type*} [TopologicalSpace X]

lemma smallHit_closed (P : Density T) (h : 0 ≤ T) (k : IsClosed K) (R d D p : ℝ)
    {q : X → Site} {Y : X → Piece} {v : X → R3} {t : X → ℝ}
    (cq : Continuous q) (cy : Continuous Y) (cv : Continuous v) (ct : Continuous t) :
    IsClosed {x | smallHit P K R d D p (q x) (Y x) (v x) (t x)} := by
  have a := jump_cont P cq.fst cv cy.fst ct
  have b := continuous_second.comp (matrix_cont P h cq cv cy.fst ct)
  have y := cy.snd.eval ct
  have c := (pos_cont P (cq.fst.prodMk ct) cv).dist y
  have e := y.dist (P.move_cont (continuous_const (y:=(0:ℝ))) ct cy.fst).fst
  have i : IsClosed {x | (t x,v x) ∈ close P K (q x).1 (Y x).2 d p} := by
    unfold close
    simp only [ofPred_and]
    exact (k.preimage (pre_cont P cq.fst cv)).inter
      ((isClosed_le continuous_const (ct.sub cq.fst.fst).abs).inter (isClosed_le c continuous_const))
  unfold smallHit
  simp only [ofPred_and]
  exact (isClosed_le cv.norm continuous_const).inter (i.inter
    ((isClosed_le e continuous_const).inter ((isClosed_le continuous_const a.norm).inter
      (isClosed_le b continuous_const))))

theorem hits_closed (P : Density T) (h : 0 ≤ T) (k : IsClosed K) (R d D p : ℝ)
    (j : IsClosed J) {q : X → Site} {Y : X → Piece} {v : X → R3}
    (cq : Continuous q) (cy : Continuous Y) (cv : Continuous v) :
    IsClosed {x | v x ∈ hits P K R d D p J (q x) (Y x)} := by
  apply project (isCompact_Icc.inter_right j)
    (smallHit_closed P h k R d D p (cq.comp continuous_fst) (cy.comp continuous_fst)
      (cv.comp continuous_fst) continuous_snd)
end

theorem crowd_closed (P : Density T) (h : 0 ≤ T) (k : IsClosed K) (R d p : ℝ)
    (dn : 0 ≤ D) (j : IsClosed J) :
    IsClosed (crowd P K R d D p J) := by
  let E := {e : (Site × Piece) × R3 | e.2 ∈ hits P K R d D p J e.1.1 e.1.2}
  have m : IsClosed E := hits_closed P h k R d D p j
    continuous_fst.fst continuous_fst.snd continuous_snd
  have g : ∀ z ∈ E, z.2 ∈ closedBall (0:R3) R := by
    rintro z ⟨t,_,m⟩
    exact mem_closedBall_zero_iff.mpr m.1
  have b := closed_section (velocities R) (isCompact_closedBall _ _) m g (p^(0.000025:ℝ))
  exact (isClosed_Icc.preimage continuous_fst.fst).inter
    ((isClosed_le continuous_snd.norm continuous_const).inter (project (pieces_compact dn) b))


end
end CoulombR12.Rectangular
