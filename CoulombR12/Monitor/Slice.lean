import CoulombR12.Monitor.Local
import CoulombR3.Section3.StopSlice

/-! Physical measures and velocity shells commute with restriction
to a prefix. These identities require no global field smallness. -/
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

open Stop (take_pulse)

namespace Setup
variable (l : Setup P) (m : s ∈ Icc 0 P.t₁)

theorem nn (l : Setup P) : 0 ≤ P.t₁ := l.h0 ▸ P.ht
def slice (l : Setup P) (m : s ∈ Icc 0 P.t₁) :=
  P.restrict 0 s m.1 ⟨l.h0.le,l.nn⟩ ⟨l.h0.le.trans m.1,m.2⟩

lemma sliced : Setup (l.slice m) := ⟨⟨rfl,l.n₃⟩,l.size⟩

abbrev part (l : Setup P) (m : s ∈ Icc 0 P.t₁) (e : LocalEdge P) : LocalEdge (l.slice m) := e

lemma part_labels (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (j : Sym2 (Fin n)) :
    Sync.labels (P:=l.slice m) hn hc j = l.part m (Sync.labels hn hc j) := rfl

lemma part_weight (e : LocalEdge P) : (l.part m e).omega T Tbar A =
    (e.omega T Tbar A).restrict (Iic s) := by
  unfold LocalEdge.omega GroupSystem.pulseWeightMeasure
  rw [Measure.restrict_smul,take_pulse _ m]
  rfl

lemma part_d (e : LocalEdge P) : (l.part m e).dStar Tbar =
    (e.dStar Tbar).restrict (Iic s) := (take_pulse _ m).symm

lemma part_mass (e : LocalEdge P) (E : Set ℝ) :
    ((l.part m e).omega T Tbar A).real E = Wt e T Tbar A E s := by
  rw [l.part_weight m,Measure.real,Measure.restrict_apply' measurableSet_Iic,inter_comm]; rfl

lemma part_D (e : LocalEdge P) (E : Set ℝ) :
    ((l.part m e).dStar Tbar).real E = Dt e Tbar E s := by
  rw [l.part_d m,Measure.real,Measure.restrict_apply' measurableSet_Iic,inter_comm]; rfl

lemma on_window (e : LocalEdge P) (j : ℕ) :
    Iic s ∩ (l.part m e).scaleWindow j = Iic s ∩ e.scaleWindow j := by
  ext t
  by_cases h : t ≤ s
  · have a := max_le h m.1
    have b := a.trans m.2
    change (_ ∧ _ < P.qScale _ _ (min s _) ∧ P.qScale _ _ (min s _) ≤ _) ↔ _
    unfold LocalEdge.scaleWindow
    simp only [min_eq_right a,min_eq_right b,mem_inter_iff,mem_ofPred_eq]; rfl
  simp [h]

lemma wt_window (e : LocalEdge P) (j : ℕ) :
    ((l.part m e).omega T Tbar A).real ((l.part m e).scaleWindow j) =
    Wt e T Tbar A (e.scaleWindow j) s := by
  rw [l.part_mass m,Wt,PrefixMass.mass,l.on_window m]
  rfl

lemma d_window (e : LocalEdge P) (j : ℕ) :
    ((l.part m e).dStar Tbar).real ((l.part m e).scaleWindow j) =
    Dt e Tbar (e.scaleWindow j) s := by
  rw [l.part_D m,Dt,PrefixMass.mass,l.on_window m]
  rfl

lemma outside (e : LocalEdge P) :
    (l.part m e).outsideMass T Tbar A = Rt e T Tbar A s := by
  unfold LocalEdge.outsideMass Rt spread
  congr 1
  exact congrArg (· '' Icc (-Tbar) T) (funext fun z =>
    l.part_mass m e (tailSet (P.N ^ (-(3 / 100 : ℝ))) z))

lemma localD (e : LocalEdge P) (a b : ℝ) :
    (l.part m e).localD (Icc a b) = Dt e Tbar (Icc a b ∩ Ioi 0) s := by
  rw [← l.part_D m,← D_local _ Tbar (l.sliced m).h0 _ measurableSet_Icc]
  exact Dend _ _ m.1 _


end Setup
end
end CoulombR12.Monitor
