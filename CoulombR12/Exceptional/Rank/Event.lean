import CoulombR12.Exceptional.Rank.Residual

/-! Four directions suffice, the launch date and the three coordinate
directions in the varied velocity. All high-minor events are closed. -/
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
namespace Rank
variable {M : ℝ} {Y : Piece} {j y : R3} {J : Set ℝ}

abbrev Direction := Option (Fin 3)

def column (P : Density T) (q : Site) (v : R3) (t : ℝ) : Direction → R3
  | none => blockA P q.1.1 t (q.1.2,v) (q.2-v)
  | some i => blockB P q.1.1 t (q.1.2,v) (axis i)

def test (P : Density T) (Y : Piece) (R p : ℝ) (i : Direction)
    (q : Site) (v : R3) (t : ℝ) : Prop :=
  q.1.1 ∈ Icc 0 T ∧ ‖q.2‖ ≤ R ∧ ‖v‖ ≤ R ∧
    dist (pos P (q.1,t) v) (Y.2 t) ≤ p ∧
    Big p (jump P q.1 v Y.1 t) (column P q v t i)

def event (P : Density T) (Y : Piece) (R p : ℝ) (I : Set ℝ) (i : Direction)
    (z : PhasePoint) :=
  {e : ℝ × R3 | ∃ t ∈ Icc 0 T ∩ I, test P Y R p i (site P z e.1) e.2 t}

theorem site_cont (P : Density T) (z : PhasePoint) : Continuous (site P z) :=
  (continuous_id.prodMk (P.curve_cont 0 z).fst).prodMk (P.curve_cont 0 z).snd

section
variable {X : Type*} [TopologicalSpace X]

theorem test_closed (P : Density T) (tn : 0 ≤ T) (Y : Piece) (R p : ℝ) (i : Direction)
    {q : X → Site} {v : X → R3} {t : X → ℝ}
    (cq : Continuous q) (cv : Continuous v) (ct : Continuous t) :
    IsClosed {x | test P Y R p i (q x) (v x) (t x)} := by
  have j := jump_cont P cq.fst cv (continuous_const (y:=Y.1)) ct
  have c : Continuous fun x => column P (q x) (v x) (t x) i := by
    cases i with
    | none => exact blockA_cont P tn cq.fst.fst ct (cq.fst.snd.prodMk cv) (cq.snd.sub cv)
    | some i => exact blockB_cont P tn cq.fst.fst ct (cq.fst.snd.prodMk cv)
                  (continuous_const (y:=axis i))
  have d := (pos_cont P (cq.fst.prodMk ct) cv).dist (Y.2.continuous.comp ct)
  unfold test
  simp only [ofPred_and]
  exact (isClosed_Icc.preimage cq.fst.fst).inter ((isClosed_le cq.snd.norm continuous_const).inter
    ((isClosed_le cv.norm continuous_const).inter ((isClosed_le d continuous_const).inter
      (big_closed j c p))))

lemma event_closed (P : Density T) (tn : 0 ≤ T) (Y : Piece) (R p : ℝ) (k : IsClosed I)
    (i : Direction) (z : PhasePoint) : IsClosed (event P Y R p I i z) :=
  project (isCompact_Icc.inter_right k)
    (test_closed P tn Y R p i ((site_cont P z).comp continuous_fst.fst)
      continuous_fst.snd continuous_snd)
end

def factor (P : Density T) (R D : ℝ) := max (comparable P R D)
  (max (growth P*(2*R+1)) ((R+P.M*T)+(D+P.M*T)))

lemma factor_nn (P : Density T) (rn : 0 ≤ R) (D : ℝ) : 0 ≤ factor P R D :=
  le_trans (le_trans (mul_nonneg (growth_pos P).le (by positivity : 0 ≤ 2*R+1))
    (le_max_left ..)) (le_max_right ..)

lemma test_bound {q : Site} {i : Direction} (h : test P Y R p i q v t)
    (ht : t ∈ Icc 0 T) (y : Y ∈ pieces D) :
    ‖jump P q.1 v Y.1 t‖ ≤ factor P R D ∧ ‖column P q v t i‖ ≤ factor P R D := by
  obtain ⟨ha,b,c,_⟩ := h
  have yv : ‖Y.1.2‖ ≤ D := (norm_snd_le _).trans (mem_closedBall_zero_iff.mp y.1)
  have rn := (norm_nonneg _).trans b
  have h₀ := left_mem_Icc.mpr (ha.1.trans ha.2)
  refine ⟨?_,?_⟩
  · exact (norm_sub_le ..).trans ((add_le_add (P.speed (z:=(q.1.2,v)) ha ht c)
      (P.speed (z:=Y.1) h₀ ht yv)).trans ((le_max_right ..).trans (le_max_right ..)))
  refine le_trans ?_ ((le_max_left ..).trans (le_max_right ..))
  cases i with
  | none =>
    exact (blockA_bound P ha ht (q.1.2,v) (q.2-v)).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le ..).trans (by linarith)) (growth_pos _).le)
  | some i =>
    exact (blockB_bound P ha ht (q.1.2,v) (axis i)).trans
      (mul_le_mul_of_nonneg_left (by rw [axis_norm]; linarith) (growth_pos _).le)

lemma test_time (h : t ∈ Icc 0 T) : |t| ≤ T := (abs_of_nonneg h.1).trans_le h.2

end Rank
end Exceptional
end
end CoulombR12
