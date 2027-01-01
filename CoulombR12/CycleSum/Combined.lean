import CoulombR12.CycleSum.Split

/-! At small values of a third gap use both wide gaps. Else use the third gap once. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleSum
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime
open CoulombR3.Section2.Background
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}
open Returns.Chart (Twin Dates gap record record_of_hit record_meas record_finite)
variable {D B η κ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ} {z : Twin}
variable {l h b w f v : V} {m J A L D₁ δ : ℝ}
variable {Z : V → Motion} {p q J : V → ℝ} {G E : Set (V → ℝ)} {k : V}
  {Y M x₀ y₀ : ℝ}

theorem combined (a : CycleTime.Ready c K Z p q J D C G) (cp : 4 ≤ C)
    (ne : j ≠ i) (ki : k ≠ i) (kj : k ≠ j) (dp : 0 < δ)
    (lo : ∀ t ∈ G, D ≤ Lag.gap c t i) (hi : ∀ t ∈ G, D ≤ Lag.gap c t j)
    (yn : 0 ≤ Y) (u : rate c q J D C i j * δ^2 ≤ Y^2) (v : rate c q J D C j k ≤ δ*Y^2) :
    bill c K Z p q G ≤ ENNReal.ofReal (3*Y) := by
  have pc : 0 < C := by linarith
  have h := cover (G:=G) c k a.dp cp dp
  unfold bill score
  refine (lintegral_mono_set h).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [←sum yn]
  apply add_le_add
  · have b := a.sub (a.meas.inter (on_m c k (C*(δ*D)))) inter_subset_left
    refine square b ne (b.large ki dp (fun t h => lo t h.1) (fun _ h => h.2))
      (b.large kj dp (fun t h => hi t h.1) (fun _ h => h.2)) ?_ yn ?_
    · have := a.pos i
      positivity
    refine le_trans (le_of_eq ?_) u
    unfold rate
    ring
  refine (lintegral_iUnion_le _ _).trans (tsum_le_tsum fun n => ?_)
  have p : 0 < 4^n*δ := by positivity
  have b := a.sub (a.meas.inter ((high_m c k (4^n*δ*D)).inter
    (on_m c k (C*(4^n*δ*D))))) inter_subset_left
  refine square b kj (b.large kj p (fun t h => hi t h.1) (fun _ h => h.2.2))
    (b.free k p (fun _ h => h.2.1) (fun _ h => h.2.2)) ?_ (by positivity) (step dp n v)
  have := a.pos j
  positivity

end
end CoulombR12.CycleSum
