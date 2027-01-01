import CoulombR12.Monitor.Slice

/-! Restriction preserves the local tests at every earlier date. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit CoulombR3.Section2.PrefixMass
namespace CoulombR12.Monitor
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
open Passages
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C T Tbar A ψ c β γ r v s t Q a b L D : ℝ} {p : LocalTestParams} {P : GroupSystem n}
  {e f : LocalEdge P} {u : Graph.Settings} {r₁ : Coordinates.Range}

namespace Setup
variable (l : Setup P) (m : s ∈ Icc 0 P.t₁)
lemma earlier_W (d : t ≤ s) (e : LocalEdge P) (E : Set ℝ) :
    Wt (l.part m e) T Tbar A E t = Wt e T Tbar A E t := by
  have q := l.part_mass (T:=T) (Tbar:=Tbar) (A:=A) m e (Iic t ∩ E)
  unfold Wt PrefixMass.mass at *
  rw [← inter_assoc,inter_eq_self_of_subset_right (Iic_subset_Iic.mpr d)] at q
  exact q

lemma earlier_D (d : t ≤ s) (e : LocalEdge P) (E : Set ℝ) :
    Dt (l.part m e) Tbar E t = Dt e Tbar E t := by
  have q := l.part_D (Tbar:=Tbar) m e (Iic t ∩ E)
  unfold Dt PrefixMass.mass at *
  rw [← inter_assoc,inter_eq_self_of_subset_right (Iic_subset_Iic.mpr d)] at q
  exact q

lemma earlier_R (d : t ≤ s) (e : LocalEdge P) :
    Rt (l.part m e) T Tbar A t = Rt e T Tbar A t := by
  unfold Rt spread
  congr 1
  exact congrArg (· '' Icc (-Tbar) T) (funext fun z =>
    l.earlier_W m d e (tailSet (P.N ^ (-(3 / 100 : ℝ))) z))

lemma earlier_shell (d : t ≤ s) (e : LocalEdge P) (j : ℕ) :
    Iic t ∩ (l.part m e).scaleWindow j = Iic t ∩ e.scaleWindow j := by
  have w := congrArg (Iic t ∩ ·) (l.on_window m e j)
  rwa [← inter_assoc,←inter_assoc,inter_eq_self_of_subset_left (Iic_subset_Iic.mpr d)] at w

lemma earlier_Wj (d : t ≤ s) (e : LocalEdge P) (j : ℕ) :
    Wt (l.part m e) T Tbar A ((l.part m e).scaleWindow j) t =
      Wt e T Tbar A (e.scaleWindow j) t := by
  rw [l.earlier_W m d,Wt,PrefixMass.mass,l.earlier_shell m d]; rfl
lemma earlier_Dj (d : t ≤ s) (e : LocalEdge P) (j : ℕ) :
    Dt (l.part m e) Tbar ((l.part m e).scaleWindow j) t = Dt e Tbar (e.scaleWindow j) t := by
  rw [l.earlier_D m d,Dt,PrefixMass.mass,l.earlier_shell m d]; rfl

lemma pair_slice (d : t ≤ s) (p : LocalTestParams) (e f : LocalEdge P) :
    pairAt T Tbar p A (l.part m e) (l.part m f) t ↔ pairAt T Tbar p A e f t := by
  simp only [pairAt,l.earlier_Wj m d,l.earlier_Dj m d,l.earlier_R m d]
  simp only [l.earlier_W m d,l.earlier_D m d]
  rfl

lemma interval_slice (d : t ≤ s) (p : LocalTestParams) (e : LocalEdge P) (a b : ℝ) :
    intervalAt T Tbar p A (l.part m e) t a b ↔ intervalAt T Tbar p A e t a b := by
  unfold intervalAt
  rw [l.earlier_W m d]
  have v : (∑ f ∈ (l.part m e).neighbors, Dt f Tbar (Icc a b ∩ Ioi 0) t) =
      ∑ f ∈ e.neighbors, Dt f Tbar (Icc a b ∩ Ioi 0) t :=
    Finset.sum_congr (rfl : e.neighbors = e.neighbors) fun f _ => l.earlier_D m d f _
  rw [v]; rfl

lemma interval_hit_slice (d : t ≤ s) (p : LocalTestParams) (e : LocalEdge P) :
    intervalHit T Tbar p A (l.part m e) t ↔ intervalHit T Tbar p A e t := by
  simp only [intervalHit,l.interval_slice m d]
  rfl

lemma local_slice (d : t ≤ s) (p : LocalTestParams) :
    localAt T Tbar p A (l.slice m) t ↔ localAt T Tbar p A P t := by
  constructor <;> rintro (⟨e,f,a,t⟩|⟨e,t⟩)
  · exact .inl ⟨e,f,a,(l.pair_slice m d p e f).mp t⟩
  · exact .inr ⟨e,(l.interval_hit_slice m d p e).mp t⟩
  · exact .inl ⟨l.part m e,l.part m f,a,(l.pair_slice m d p e f).mpr t⟩
  exact .inr ⟨l.part m e,(l.interval_hit_slice m d p e).mpr t⟩

lemma at_local (tp : 0 < T) (r : Coordinates.Range) (p : 0 < s)
    (old : ∀ u ∈ Ico 0 s, ¬localHit r T Tbar A P u) (i : ℕ) (v : i ≤ r.g+1) :
    NoStrictPhysicalLocalTests (l.slice m) (Scales.params r i) T Tbar A := by
  apply first_tests (P:=l.slice m) rfl tp (l.sliced m).n₃ p
  intro t z
  exact safe (l.sliced m) fun u => old t z
    ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le v),(l.local_slice m z.2.le _).mp u⟩


end Setup
end
end CoulombR12.Monitor
