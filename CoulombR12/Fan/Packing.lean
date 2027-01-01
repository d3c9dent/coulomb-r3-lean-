import CoulombR12.Fan.Trees

/-! A deterministic implication for every prefix that satisfies the first launch bound. -/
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

theorem certify (p : Ready F R D₀ d n) (b : Region F J d W₀ n)
    (o : Checked F W₀ x₀ P)
    (v : Net F.extended n e)
    (l : Match F.extended u₀.A D₀ P x₀.val i j e)
    (a : ∀ l, x₀.val l ∈ J) (z : ∀ l, supported F.extended (x₀.val l)) :
    Certificates F J R d u₀.ψ e x₀.val (effective F u₀ P x₀.val) i j := by
  refine ⟨accepted (u₀:=u₀) p b o v l,?_,?_,?_,symmetric F u₀ P x₀.val⟩
  · intro r g e t
    exact ⟨a r,z r,l.hit i r (plain e t) _ _ l.start (l.internal _ (plain_regular g))⟩
  · intro r g e t
    exact ⟨a r,z r,l.hit j r (plain e t) _ _ l.stop (l.internal _ (plain_regular g))⟩
  · intro r s g h e
    refine ⟨a s,z s,?_⟩
    by_cases t : tag F u₀.ψ x₀.val r s
    · exact .inr ⟨a r,a s,t⟩
    exact .inl ⟨a r,z r,flip.mpr (l.hit r s (plain e t) _ _ (l.internal _ (plain_regular g))
      (l.internal _ (plain_regular h)))⟩

def Few (F : FlowData a T) (u : Graph.Settings) (y : Sample n) (P : GroupSystem n) (M : ℕ) :=
  ∀ (i j : Fin n) (m : ℕ) (v : Fin m → FanWalk n), disjoint v →
    (∀ k, Between (effective F u P y) i j (v k)) → m ≤ M

def Guaranteed (F : FlowData a T) (u : Graph.Settings) (cs : ℝ)
    (W : Monitor.Targets) (M : ℕ) (y : Sample n) :=
  ∀ (s : y ∈ Particles.safe 0) (P : GroupSystem n), Checked F W ⟨y,s⟩ P →
    (∀ i, supported F.extended (y i)) →
    (∀ i j : Fin n, i ≠ j → (1 : ℝ)/n ≤ ‖(y i).1-(y j).1‖) →
    Initial.lone F u.ψ u.A y →
    bulkArmCondition P T u.A ⌊probeLog n⌋₊ cs → Trees F u P y →
    Few F u y P M

theorem packing {entry : Fin m → FanEndpointPair} {cs cp : ℝ}
    (nt : 1 < (n:ℝ)) (p : Ready F R D₀ d n) (b : Region F J d W₀ n)
    (a : ∀ l, y₀ l ∈ J) (probe : Probe F.extended cp y₀)
    (v : ∀ i, Net F.extended n (entry i))
    (cover : Cover F.extended u₀.A cs cp D₀ n entry)
    (h : ∀ i, limited F J R d u₀.ψ C (entry i) y₀) :
    Guaranteed F u₀ cs W₀ (bound C) y₀ := by
  intro s P o z sep q arms tree i j m u dis t
  obtain ⟨l,L⟩ := cover _ _ z sep probe o.orbit arms tree.physical i j
  exact (certify (u₀:=u₀) p b o (v l) L a z).card q nt tree.present (h l) dis t

end
end CoulombR12.Fan
