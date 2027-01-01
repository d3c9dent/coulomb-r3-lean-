import CoulombR12.Monitor.Slice
import CoulombR12.Initial.Clear

/-! At time zero, all local scales are admissible under the initial
physical event. The endpoint of the full orbit is left unchanged. -/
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
variable (l : Setup P)

lemma no_local (m : (0:ℝ) ∈ Icc 0 P.t₁)
    (u : Start.Clear (l.slice m) p T Tbar A) : ¬localAt T Tbar p A P 0 := by
  rintro (⟨e,f,a,q⟩|⟨e,_,i,j,_,_,_,_,_,v⟩)
  · have w := l.part_mass (T:=T) (Tbar:=Tbar) (A:=A) m f univ
    rcases q with ⟨k,_,(hw|⟨hw,hd⟩),g⟩|⟨g,_⟩|⟨g,b⟩
    · rw [←w] at g
      exact (u.weight (l.part m e) (l.part m f) a k (by rw [←l.wt_window m] at hw; exact hw)).not_ge g
    · rw [←w] at g
      exact (u.slow (l.part m e) (l.part m f) a k hw (by rw [←l.d_window m] at hd; exact hd)).not_ge g
    · rw [←w] at g; exact (u.spread _).not_ge g
    · rw [←w] at b
      exact (u.deflection (l.part m e) (l.part m f) a (by rw [←l.part_mass m] at g; exact g)).not_ge b
  have z := u.interval (l.part m e) (Icc i j)
  have d : (∑ f ∈ (l.part m e).neighbors, f.localD (Icc i j)) =
      ∑ f ∈ e.neighbors, Dt f Tbar (Icc i j ∩ Ioi 0) 0 :=
    Finset.sum_congr (rfl : e.neighbors = e.neighbors) fun f _ => l.localD m f i j
  exact z.not_ge (v.trans d.ge)


end Setup

lemma clear_more (r : Coordinates.Range) (h : Start.Clear P r.p T Tbar A)
    (u : 1 ≤ P.N) (i : ℕ) : Start.Clear P (Scales.params r i) T Tbar A := by
  refine ⟨h.weight,h.slow,h.spread,h.deflection,?_⟩
  intro e J
  apply (h.interval e J).trans_le
  apply Real.rpow_le_rpow_of_exponent_le u
  have d : (Scales.params r i).nu ≤ r.p.nu := ((Scales.mono r).antitone (Nat.zero_le i)).trans_eq (Scales.start r)
  unfold LocalTestParams.chi; linarith

theorem outset (l : Setup P) (r : Coordinates.Range) (h : 0 < Tbar)
    (u : Start.Outcome (Initial.original B) r.p A b r.δ r.R (Start.snap P)) :
    ¬localHit r T Tbar A P 0 := by
  rintro ⟨i,_,g⟩
  have m : (0:ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl,l.nn⟩
  have v := u.clear (l.slice m) l.size rfl rfl T Tbar h
  exact l.no_local m (clear_more r v ((by norm_num : (1:ℝ)≤3).trans l.n₃) i) g
end
end CoulombR12.Monitor
