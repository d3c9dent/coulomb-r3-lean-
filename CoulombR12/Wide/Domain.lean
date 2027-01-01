import CoulombR12.Wide.Directions

/-! Closed hit sets. The enlarged event remembers a true witness at distance at most p in the time variable. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Wide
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
open Rectangular
variable {X B : R3 →L[ℝ] R3} {j g u : R3} {f : R3 →L[ℝ] ℝ}
  {D : ℝ} {l : Launch} {Y : Piece} {I J : Set ℝ} {e : Site}

open Exceptional.Rank (start kick drift drift_nn date_change shifted shifted_norm remainder)
variable {z' : PhasePoint} {w' : R3} {i k : Axis}

def seen (P : Density T) (Y : Piece) (R p : ℝ) (e : Site) (v : R3) (s : ℝ) : Prop :=
  e.1.1 ∈ Icc 0 T ∧ ‖e.2‖ ≤ R ∧ ‖v‖ ≤ R ∧ dist (pos P (e.1,s) v) (Y.2 s) ≤ p

def shot (P : Density T) (Y : Piece) (R p : ℝ) (i k : Axis) (e : Site) (v : R3) (s : ℝ) : Prop :=
  seen P Y R p e v s ∧ goodPair p (posColumn P e v Y.1 s i) (posColumn P e v Y.1 s k)

def thick (P : Density T) (Y : Piece) (R p : ℝ) (I : Set ℝ) (z : PhasePoint) (i k : Axis) :=
  {h : Space | ∃ s ∈ Icc 0 T ∩ I, |h.2-s| ≤ p ∧
     shot P Y R p i k (site P z h.1.1) (shifted P z h.1.1 h.1.2) s}

def high (P : Density T) (Y : Piece) (R p : ℝ) (I : Set ℝ) (z : PhasePoint) :=
  {l : Launch | ∃ s ∈ Icc 0 T ∩ I, seen P Y R p (site P z l.1) l.2 s ∧
     p^(0.001:ℝ) ≤ ‖l.2 - (site P z l.1).2‖ ∧
     p^(0.43:ℝ) ≤ sigma (matrix P (site P z l.1) l.2 Y.1 s) 1}

lemma pair_closed {X : Type*} [TopologicalSpace X] {j y : X → R3}
    (hj : Continuous j) (hy : Continuous y) (p : ℝ) :
    IsClosed {x | goodPair p (j x) (y x)} := by
  have cv : Continuous fun a : X × (R3 →L[ℝ] ℝ) => minor a.2 (j a.1) (y a.1) := by
    simp only [minor_apply]
    fun_prop
  have h := project (isCompact_closedBall (0:R3 →L[ℝ] ℝ) 1)
    (isClosed_le (continuous_const (y:=p^(0.433:ℝ))) cv.norm)
  simpa only [goodPair,ofPred_and,mem_closedBall_zero_iff,mem_ofPred_eq] using
    (isClosed_le (continuous_const (y:=p^(0.002:ℝ))) hj.norm).inter h

section
variable {X : Type*} [TopologicalSpace X] {f : X → Site} {V : X → R3} {τ : X → ℝ}

lemma seen_closed (P : Density T) (Y : Piece) (R p : ℝ)
    (cf : Continuous f) (cv : Continuous V) (ct : Continuous τ) :
    IsClosed {x | seen P Y R p (f x) (V x) (τ x)} := by
  have d := (pos_cont P (cf.fst.prodMk ct) cv).dist (Y.2.continuous.comp ct)
  unfold seen
  simp only [ofPred_and]
  exact (isClosed_Icc.preimage cf.fst.fst).inter ((isClosed_le cf.snd.norm continuous_const).inter
    ((isClosed_le cv.norm continuous_const).inter (isClosed_le d continuous_const)))

lemma col_cont (P : Density T) (tn : 0 ≤ T) (Y : Piece) (i : Axis)
    (cf : Continuous f) (cv : Continuous V) (ct : Continuous τ) :
    Continuous (fun x => posColumn P (f x) (V x) Y.1 (τ x) i) := by
  rcases i with _|(_|m)
  · exact jump_cont P cf.fst cv (continuous_const (y:=Y.1)) ct
  · exact blockA_cont P tn cf.fst.fst ct (cf.fst.snd.prodMk cv) (cf.snd.sub cv)
  · exact blockB_cont P tn cf.fst.fst ct (cf.fst.snd.prodMk cv) (continuous_const (y:=axis m))

lemma shot_closed (P : Density T) (tn : 0 ≤ T) (Y : Piece) (R p : ℝ) (i k : Axis)
    (cf : Continuous f) (cv : Continuous V) (ct : Continuous τ) :
    IsClosed {x | shot P Y R p i k (f x) (V x) (τ x)} :=
  (seen_closed P Y R p cf cv ct).inter
    (pair_closed (col_cont P tn Y i cf cv ct) (col_cont P tn Y k cf cv ct) p)
end

lemma thick_closed (P : Density T) (tn : 0 ≤ T) (Y : Piece) (R p : ℝ) (ci : IsClosed I)
    (z : PhasePoint) (i k : Axis) : IsClosed (thick P Y R p I z i k) := by
  have f : Continuous fun h : Space × ℝ => site P z h.1.1.1 :=
    (Rank.site_cont P z).comp continuous_fst.fst.fst
  exact project (isCompact_Icc.inter_right ci)
    ((isClosed_le (continuous_fst.snd.sub continuous_snd).abs continuous_const).inter
      (shot_closed P tn Y R p i k f (f.snd.add continuous_fst.fst.snd) continuous_snd))

lemma high_closed (P : Density T) (tn : 0 ≤ T) (Y : Piece) (R p : ℝ) (ci : IsClosed I)
    (z : PhasePoint) : IsClosed (high P Y R p I z) := by
  have f : Continuous fun h : Space => site P z h.1.1 :=
    (Rank.site_cont P z).comp continuous_fst.fst
  have u := continuous_second.comp (matrix_cont P tn f continuous_fst.snd
    (continuous_const (y:=Y.1)) continuous_snd)
  exact project (isCompact_Icc.inter_right ci)
    ((seen_closed P Y R p f continuous_fst.snd continuous_snd).inter
      ((isClosed_le continuous_const (continuous_fst.snd.sub f.snd).norm).inter
       (isClosed_le continuous_const u)))

lemma col_bound {q : Site} (h : seen P Y R p q v t)
    (ht : t ∈ Icc 0 T) (y : Y ∈ pieces D) :
    (i : Axis) → ‖posColumn P q v Y.1 t i‖ ≤ Rank.factor P R D := by
  obtain ⟨ha,b,c,_⟩ := h
  have yv : ‖Y.1.2‖ ≤ D := (norm_snd_le _).trans (mem_closedBall_zero_iff.mp y.1)
  have rn := (norm_nonneg _).trans b
  have h₀ := left_mem_Icc.mpr (ha.1.trans ha.2)
  rintro (_|i)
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



end
end CoulombR12.Wide
