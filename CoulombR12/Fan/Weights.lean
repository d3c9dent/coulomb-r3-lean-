import CoulombR12.Fan.Pass

/-! Presence uses the original physical threshold, together with all initial forecast marks. The enlarged graph weights will only be used to pay for trees. -/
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

variable {w : Fin n → Fin n → ℝ} {hw : ∀ i j, w i j = w j i} {i j : Fin n}
  {walk : Fin m → FanWalk n} {y₀ : Sample n} {C : ℕ}


variable {P : GroupSystem n} {D₀ : ℝ}
open CoulombR12.Exceptional.Application

open Passages CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x₀ : Free n} {W₀ : Monitor.Targets}
    {Z₀' : ℝ} {Λ : Finset ℝ} {u₀ : Graph.Settings} {r₁ : Coordinates.Range}

open Sync
variable {e₀ : LocalEdge P}

def effective (F : FlowData a T) (u : Graph.Settings) (P : GroupSystem n) (y : Sample n)
    (i j : Fin n) :=
  let b := bulkWeight P T u.A i j
  if tag F u.ψ y i j then max 1 b else b

lemma symmetric (F : FlowData a T) (u : Graph.Settings) (P : GroupSystem n) (y : Sample n)
    (i j : Fin n) : effective F u P y i j = effective F u P y j i := by
  simp only [effective,tag_symm (i:=i) (j:=j),bulkWeight_symm P T u.A i j]

lemma dominates (F : FlowData a T) (u : Graph.Settings) (P : GroupSystem n) (y : Sample n)
    (i j : Fin n) : bulkWeight P T u.A i j ≤ effective F u P y i j := by
  unfold effective
  dsimp only
  split
  · exact le_max_right ..
  exact le_rfl

lemma criterion (l : 1 ≤ (n:ℝ)) :
    present (effective F u₀ P y₀) i j ↔
      i ≠ j ∧ (tag F u₀.ψ y₀ i j ∨ (n:ℝ)^(-α₀) ≤ bulkWeight P T u₀.A i j) := by
  have a := Real.rpow_le_one_of_one_le_of_nonpos l (neg_nonpos.mpr α₀_pos.le)
  by_cases t : tag F u₀.ψ y₀ i j
  · have b := a.trans (le_max_left 1 (bulkWeight P T u₀.A i j))
    simp [present,effective,t,b]
  simp [present,effective,t]

lemma plain (v : present (effective F u₀ P y₀) i j) (a : ¬ tag F u₀.ψ y₀ i j) :
    present (bulkWeight P T u₀.A) i j :=
  ⟨v.1,by simpa only [effective,ite_eq_right a] using v.2⟩

lemma plain_regular (v : regular (effective F u₀ P y₀) i) :
    regular (bulkWeight P T u₀.A) i :=
  fun j a => (dominates F u₀ P y₀ i j).trans (v j a)

def presentWeights (F : FlowData a T) (u : Graph.Settings) (f : Sym2 (Fin n) → LocalEdge P)
    (o : Sym2 (Fin n)) :=
  let b := Graph.values (Initial.background F) u f o
  if Marks.marked (Initial.background F) u.ψ (f o) then max 1 b else b

lemma reads (o : Strong.IsOrbit F.extended y₀ P.t₁ P) (H : Graph.Setup P)
    (u : Graph.Settings) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    Stop.Reads (effective F u P y₀) (presentWeights F u (labels hn hc)) := by
  intro i j ij
  have a := Graph.reads (B:=Initial.background F) H o.2.1 u hn hc i j ij
  have b : Marks.marked (Initial.background F) u.ψ (labels hn hc s(i,j)) ↔ tag F u.ψ y₀ i j := by
    rw [Marks.marked,Marks.init o,Marks.init o,o.2.2.2.2.1]
    change tag F u.ψ y₀ _ _ ↔ _
    rcases Sym2.eq_iff.mp (labels_spec hn hc s(i,j) (by simpa using ij)) with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r]
    rw [l,r,tag_symm]
  change bulkWeight P T u.A i j = _ at a
  simp only [effective,presentWeights,b,a]

lemma compare (h : Marks.Before (Initial.background F) P u₀.Tbar u₀.A u₀.ψ u₀.ε Λ)
    (f : Sym2 (Fin n) → LocalEdge P) :
    presentWeights F u₀ f ≤ Graph.sums (Initial.background F) u₀ f P.t₁ := by
  let H : Graph.Setup P := ⟨h.h0,h.three⟩
  intro z
  have k := H.physical h (f z)
  simp only [presentWeights,Graph.values,Graph.sums]
  split
  · rename_i b
    refine max_le ?_ k
    rw [Graph.total,ite_eq_left b,Graph.budget]
    have np : 1 ≤ P.N := by linarith [H.n₃]
    have i := u₀.pp
    have nn : 0 ≤ Graph.inflation (Initial.background F) u₀.ψ := by
      unfold Graph.inflation
      positivity
    exact (Real.one_le_rpow np nn).trans
      (le_div_self (by positivity) (H.pos _) (min_le_left ..))
  exact k

end
end CoulombR12.Fan
