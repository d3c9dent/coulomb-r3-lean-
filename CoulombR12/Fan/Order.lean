import CoulombR12.Fan.Split

/-! Read consecutive internal labels, including the first and last internal neighbours, from a physical walk. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t u R a T N p d q r L D A : ℝ}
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

variable {w : Fin n → Fin n → ℝ} {hw : ∀ i j, w i j = w j i} {i j : Fin n}
  {walk : Fin m → FanWalk n} {y₀ : Sample n} {C : ℕ}


def interior (W : FanWalk n) (u : Fin n) :=
  ∃ a, W.IsInternal a ∧ W.vert a = u

lemma usable.reg (s : usable F ψ y₀ w i j W) {u : Fin n} (h : interior W u) :
    regular w u := by
  obtain ⟨a,h,rfl⟩ := h
  exact fun l v => le_of_not_gt (fun t => s.1 ⟨a,h,l,v,t⟩)

lemma usable.untag (s : usable F ψ y₀ w i j W) {u : Fin n} (h : interior W u) :
    (i ≠ u → ¬ tag F ψ y₀ i u) ∧ (j ≠ u → ¬ tag F ψ y₀ j u) := by
  obtain ⟨a,h,rfl⟩ := h
  exact ⟨fun l t => s.2.1 ⟨a,h,l,t⟩,fun l t => s.2.2 ⟨a,h,l,t⟩⟩

lemma inside (r : W.nEdge = k+2) (a : Fin (k+1)) : interior W (route W a.val) := by
  rw [route_at W (by omega)]
  exact ⟨_,⟨by simp,by simp;omega⟩,rfl⟩

lemma present.flip (t : ∀ i j, w i j = w j i) (p : present w i j) : present w j i :=
  ⟨p.1.symm,(t i j) ▸ p.2⟩

namespace Between
variable (b : Between w i j W)
include b

lemma at_step (a : Fin W.nEdge) :
    present w (W.vert a.castSucc) (W.vert a.succ) := ⟨W.hcons a,b.weight a⟩

lemma begin_edge : present w i (route W 0) := by
  have := W.hn.1
  rw [←b.first,route_at W (by omega)]
  exact b.at_step ⟨0,by omega⟩

lemma final_edge (r : W.nEdge = k+2) : present w (route W k) j := by
  rw [←b.last,route_at W (by omega)]
  let a : Fin W.nEdge := ⟨k+1,by omega⟩
  rw [show Fin.last W.nEdge = a.succ by ext; simp [a,r] ]
  exact b.at_step a

lemma internal_edge (r : W.nEdge = k+2) (a : Fin k) :
    present w (route W a.val) (route W (a.val+1)) := by
  rw [route_at W (by omega),route_at W (by omega)]
  exact b.at_step ⟨a.val+1,by omega⟩

end Between

end
end CoulombR12.Fan
