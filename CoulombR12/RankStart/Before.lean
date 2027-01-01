import CoulombR12.RankStart.Ranks

/-! Prepare the high-probability event without testing any of the R12 graph sums. The stamped charges are simultaneous for all physical histories. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RankStart
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section2.Background
open Passages Returns Exceptional Initial
variable {n k : ℕ} {a T b s D Z σ : ℝ} {F : FlowData a T} {W : Weights}
  {y : State n} {P : GroupSystem n} {u : Graph.Settings} {r : Coordinates.Range}
  {J : Set PhasePoint} {E : Set (State n)} {hn : 3 ≤ n}
set_option synthInstance.maxSize 8192

def Before (F : FlowData a T) (r : Coordinates.Range) (u : Graph.Settings)
    (b : ℝ) (J : Set PhasePoint) (y : State n) :=
  (∀ (P : GroupSystem n) (s : ℝ), Strong.IsOrbit F.extended y s P → Launch F u P) ∧
    Start.Good (original F.extended) n u.A (Start.barrier r.p b) r.p.sigma y ∧
    ∀ i, y i ∈ J

theorem before (F : FlowData a T) (r : Coordinates.Range) (u : Graph.Settings)
    (hw : Admissible W F.toDensity) (p : limits F r u) (bp : 0 < b) :
    ∃ U : ℕ → Set PhasePoint,
      High F.extended (fun n => Before F r u b (U n)) ∧
      ∀ᶠ n : ℕ in atTop, MeasurableSet (U n) ∧ paid F n u.ψ (U n) := by
  let S := threshold_of F W hw.mass
  obtain ⟨c,cp,buf⟩ := ready_layers F S
  obtain ⟨U,t,v⟩ := regions F S hw.returns cp buf
  have l := launch_law F u p.1 hw.returns S cp buf U t v
  have z := usual F.extended r.p u.ap bp r.hd (r.hd'.trans r.hu) r.R
  refine ⟨U,(l.both (z.both v)).mono
    (Eventually.of_forall fun _ _ h => ⟨h.1,h.2.1.good,h.2.2⟩),?_⟩
  filter_upwards [t,net F p.1 S c] with n h g
  exact ⟨h.meas,g h⟩

theorem billed (m : MeasurableSet J) (p : paid F n u.ψ J)
    (nl : 1 < (n:ℝ)) (l : 1 ≤ Real.log n) (hz : u.ζ ≤ Opening.rate)
    (e : Before F r u b J y) (o : Strong.IsOrbit F.extended y s P)
    (D Z : ℝ) (hn : 3 ≤ n) (c : P.cls = fun _ => 0) :
    StartSeries.Paid (bothKernel m p u.ap nl l) r.R y (entry F u D Z hn c) := by
  have a := e.1 P s o
  have q := e.2
  have eq : Start.snap P = y := o.input
  rw [←eq] at q ⊢
  exact paid_rank a q.1 hz m p nl l q.2 r.R D Z hn c

end
end CoulombR12.RankStart
