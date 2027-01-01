import CoulombR12.CycleLong.Fold

/-! Keep the velocity overlap and the negative-time constraint before enlarging the two spatial tests. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleLong
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal
open CoulombR3.Section2.Background
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}
open Returns.Chart (Twin Dates gap record record_of_hit record_meas record_finite)
variable {D B η κ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ} {z : Twin}

def widen (P : Density T) := 4*(2+2*growth P*(T+1))+1
lemma big (F : FlowData a T) : 4 < widen F.toDensity := by
  have := growth_pos F.toDensity
  have tn : 0 ≤ T := F.origin.2
  unfold widen
  nlinarith [mul_nonneg this.le tn]

def trueTime (p q s : ℝ) := s < 0 → |s| *q ≤ p

lemma valid (F : FlowData a T) (hs : s ∈ Icc (-a) T) : |s| ∈ Icc 0 T :=
  ⟨abs_nonneg _,abs_le.mpr ⟨(neg_le_neg F.haT).trans hs.1,hs.2⟩⟩

lemma gap_lt (F : FlowData a T) (hs : s ∈ Icc (-a) T)
    (pp : 0 < p) (qp : 0 < q) (ok : trueTime p q s)
    (hit : seen K (orbit F.toDensity H) p q s z) :
    Returns.Chart.gap F.toDensity H H z |s| < widen F.toDensity*p := by
  have e := hit.2.2
  unfold Returns.Chart.gap
  rcases lt_or_ge s 0 with a|a
  · rw [drift _ _ a] at e
    have b := Negative.common F.toDensity H (z:=z.1) (w:=z.2) (valid F hs).2
      (show 0 ≤ 4*p by positivity) (show 0 ≤ 4*q by positivity) e.1 e.2
      (by nlinarith [ok a])
    unfold widen
    exact b.1.trans_lt (by nlinarith)
  rw [abs_of_nonneg a]
  rw [direct _ _ a] at e
  exact e.1.trans_lt (mul_lt_mul_of_pos_right (big F) pp)

def far (a T d p q r u : ℝ) := {v : Dates | v ∈ dates a T ∧
  d ≤ |v.2-v.1| ∧ trueTime p q v.1 ∧ trueTime r u v.2}

lemma true_m : MeasurableSet {s | trueTime p q s} := by
  have e : {s | trueTime p q s} = {s : ℝ | s < 0}ᶜ ∪ {s : ℝ | |s| *q ≤ p} :=
    Set.ext fun _ => imp_iff_not_or
  rw [e]
  exact (measurableSet_lt measurable_id measurable_const).compl.union
    (measurableSet_le (measurable_id.abs.mul_const q) measurable_const)

lemma far_m : MeasurableSet (far a T d p q r u) :=
  (show MeasurableSet (dates a T) from measurableSet_Icc.prod measurableSet_Icc).inter
    ((measurableSet_le (measurable_const (a:=d))
    (measurable_snd.sub measurable_fst).abs).inter
      (((true_m (p:=p) (q:=q)).preimage measurable_fst).inter
      ((true_m (p:=r) (q:=u)).preimage measurable_snd)))

def mark (P : Density T) (H : Force T) (K : Set PhasePoint) (R d p r : ℝ) :=
  record P H H K R (d/2) (widen P*p) (widen P*r)

def Range (P : Density T) (H : Force T) (K : Set PhasePoint) (R : ℝ) :=
  ∀ z ∈ K, ∀ t ∈ Icc 0 T, ‖H.go P 0 t z‖ < R

lemma report (F : FlowData a T) (v : Range F.toDensity H K R)
    (a₀ : a ≤ d/4) (pp : 0 < p) (qp : 0 < q) (rp : 0 < r) (up : 0 < u)
    {t : Dates} (h : t ∈ far a T d p q r u)
    (m : seen K (orbit F.toDensity H) p q t.1 z) (n : seen K (orbit F.toDensity H) r u t.2 z) :
    (z,fold t) ∈ mark F.toDensity H K R d p r := by
  obtain ⟨⟨s,t'⟩,l,e,f⟩ := h
  exact record_of_hit F.toDensity H H z m.1 m.2.1 (valid F s) (valid F t')
    (Negative.preserve_lag s.1 t'.1 a₀ l) ((norm_snd_le _).trans_lt (v z.1 m.1 _ (valid F s)))
    (v z.2 m.2.1 _ (valid F s)) (gap_lt F s pp qp e m)
    (gap_lt F t' rp up f n).le

end
end CoulombR12.CycleLong
