import CoulombR12.Fan.Admit

/-! Compatibility with ATG FanWalk. The code stores only internal labels, so a repeated physical endpoint does not create a new random variable. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

variable {ψ : ℝ}

variable {e : FanEndpointPair} {W : FanWalk n}

def route (W : FanWalk n) (j : ℕ) := W.code.2 ⟨j%299,Nat.mod_lt _ (by decide)⟩

lemma route_at (W : FanWalk n) {j : ℕ} (h : j+1 < W.nEdge) :
    route W j = W.vert ⟨j+1,by omega⟩ := by
  have v : j < 299 := by have := W.hn.2; omega
  simp only [route,FanWalk.code,Nat.mod_eq_of_lt v,dite_eq_left h]

lemma read_route (W : FanWalk n) (i : Fin (W.nEdge-1)) :
    (W.orderedLabels i).1 = route W i.val := by
  rw [route_at W (by omega)]
  rfl

def matchesTest (F : FlowData a T) (J : Set PhasePoint) (R d ψ : ℝ) (e : FanEndpointPair)
    (y : Sample n) (W : FanWalk n) :=
  (fun i : Fin (W.nEdge-1) => y (route W i.val)) ∈ check F J R d ψ n e (W.nEdge-1)

lemma matches_iff (y : Sample n) :
    (fun i : W.sampleLabels => y i.1) ∈ test F J R d ψ e W ↔
      matchesTest F J R d ψ e y W := by
  change (fun i => y (W.orderedLabels i).1) ∈ check F J R d ψ n e (W.nEdge-1) ↔ _
  simp only [matchesTest,read_route]

lemma transfer {W' : FanWalk n} (y : Sample n) (j : W.code = W'.code) :
    matchesTest F J R d ψ e y W ↔ matchesTest F J R d ψ e y W' := by
  simp only [matchesTest,route,j]
  rw [FanWalk.nEdge_eq_of_code_eq j]

lemma disjoint_labels {U V : FanWalk n}
    (h : ∀ a, U.IsInternal a → ∀ b, V.IsInternal b → U.vert a ≠ V.vert b) :
    Disjoint (FanCandidate.ofWalk U).walk.sampleLabels (FanCandidate.ofWalk V).walk.sampleLabels := by
  rw [FanCandidate.sampleLabels_ofWalk,FanCandidate.sampleLabels_ofWalk,Finset.disjoint_left]
  intro l x y
  obtain ⟨v,hv,hvl⟩ := Finset.mem_image.mp x
  obtain ⟨w,hw,hwl⟩ := Finset.mem_image.mp y
  exact h v (Finset.mem_filter.mp hv).2 w (Finset.mem_filter.mp hw).2 (hvl.trans hwl.symm)


end
end CoulombR12.Fan
