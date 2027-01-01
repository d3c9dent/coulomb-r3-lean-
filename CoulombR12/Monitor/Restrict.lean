import CoulombR12.Monitor.Law
import CoulombR12.Monitor.Earlier

/-! Common stop. Earlier occurrences and the indicator at the stopping
time agree exactly on the physical history after restriction. -/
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

open Initial (background)
open Marks Sync
open CoulombR3.Section4.Marginal (Free)
variable {F : FlowData a T} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {Z : ℝ} {Λ : Finset ℝ} {l : Sym2 (Fin n) → LocalEdge P}

variable {w : Targets} {V : VlasovBackground}

namespace Setup
variable (H : Setup P) (m : s ∈ Icc 0 P.t₁)


lemma neighbor_slice (d : t ≤ s) (e : LocalEdge P) :
    neighbor (H.part m e) T Tbar A c t ↔ neighbor e T Tbar A c t := by
  constructor
  · rintro ⟨f,j,g⟩
    exact ⟨f,j,(H.wt_slice (T:=T) (Tbar:=Tbar) (A:=A) m f d) ▸ g⟩
  rintro ⟨f,j,g⟩
  exact ⟨H.part m f,j,(H.wt_slice m f d).symm ▸ g⟩

lemma large_slice (d : t ≤ s) (e : LocalEdge P) :
    large (H.part m e) T Tbar A c t ↔ large e T Tbar A c t := by
  unfold large
  rw [H.neighbor_slice m d,H.wt_slice m e d]
  rfl

lemma occurs_slice (d : t ≤ s) (e : LocalEdge P) :
    occurs V u.Tbar u.A u.ψ u.ε Λ (H.part m e) t ↔ occurs V u.Tbar u.A u.ψ u.ε Λ e t := by
  unfold occurs onMark noMark
  simp only [H.large_slice m d,H.neighbor_slice m d]
  rfl

lemma loops_slice (d : t ≤ s) :
    loops (· ≤ ·) F r₁ u (H.part m ∘ l) t ↔ loops (· ≤ ·) F r₁ u l t := by
  unfold loops loopAt
  rw [H.quant_slice m d,H.sums_slice m u _ l d]

lemma tree_slice (d : t ≤ s) :
    tree (· ≤ ·) F u (H.part m ∘ l) i t ↔ tree (· ≤ ·) F u l i t := by
  unfold tree Graph.realMass
  simp only [comp_apply,H.wt_slice m _ d]
  rfl

lemma launch_slice (d : t ≤ s) :
    launching F u w (H.part m ∘ l) x t ↔ launching F u w l x t := by
  unfold launching LaunchTest.stops
  simp only [mem_ofPred_eq,H.tree_slice m d]

lemma previous (d : t ≤ s) :
    fires (P:=H.slice m) F r₁ u D Z Λ w hn hc x t ↔ fires F r₁ u D Z Λ w hn hc x t := by
  unfold fires
  let g := labels hn hc
  have gc : labels (P:=H.slice m) hn hc = H.part m ∘ g := rfl
  rw [gc,H.cross_slice m d,H.loops_slice m d,H.launch_slice m d]
  refine or_congr_right <| or_congr ?_ (or_congr Iff.rfl (or_congr ?_ Iff.rfl))
  · unfold localHit
    simp only [H.local_slice m d]
  constructor
  · rintro ⟨e,v⟩
    exact ⟨e,(H.occurs_slice m d e).mp v⟩
  rintro ⟨e,v⟩
  exact ⟨H.part m e,(H.occurs_slice m d e).mpr v⟩

end Setup
end
end CoulombR12.Monitor
