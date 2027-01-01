import CoulombR12.Comparison.Curves

/-! Obtain one admissible continuation for each true particle on the stopped prefix, using only the original bulk test group of its component. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Comparison
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

def Represents (F : FlowData a T) (k₀ : ℕ) (D : ℝ) (m : ℕ) :=
  ∀ k ≤ k₀, ∀ B : TestGroup k,
    B.L₀ = F.C → B.G = 1 → B.C₀ = F.c₀ → B.Emax = F.C → B.t₁ ≤ T →
    (∀ i, ∀ t ∈ B.J, B.F i t = selfField F.f t (B.x i t)) →
    ∀ i, ∀ p : ℝ, B.N ^ (-(0.499:ℝ)) ≤ p →
      ∃ Z ∈ good F.toDensity D p m, EqOn Z (B.x i) B.J

theorem uniform (F : FlowData a T) (k₀ : ℕ) :
    ∃ (D : ℝ) (m : ℕ), 0 < D ∧ Represents F k₀ D m :=
  Exceptional.Application.representatives F.toDensity k₀ F.pos zero_le_one F.c₀ F.C

def Grouped (F : FlowData a T) (k₀ : ℕ) (B : GroupSystem n) (H : SimpleGraph (Fin n)) :=
  ∀ U, IsUnionOfOneOrTwoStrongComponents H U → FormsBulkTestGroupOn F.base B B.t₁ k₀ U

theorem continued (u : Represents F k₀ D m) (g : Grouped F k₀ B H)
    (f : B.N = n) (h : B.t₁ ≤ T) (i : Fin n) (r : LaunchTest.fine n ≤ radius n) :
    ∃ Z ∈ good F.toDensity D (radius n) m, EqOn Z (B.x i) (Icc 0 B.t₁) := by
  obtain ⟨k,e,Y,_,hk,beg,z,t,N,L,C₀,E,G,_,a₁,_,_,p⟩ :=
    g (bulkStrongComponent H i ∪ bulkStrongComponent H i) ⟨i,i,rfl⟩
  obtain ⟨j,b⟩ := (beg i).mp (Finset.mem_union_left _ (self_mem_bulkStrongComponent H i))
  have sub : Y.J = Icc 0 B.t₁ := by rw [GroupSystem.J,z,t]
  have field (w) (v) (hv : v ∈ Y.J) : Y.F w v = selfField F.f v (Y.x w v) := by
    rw [p]
    rw [sub] at hv
    exact F.e_eq (Icc_subset_Icc le_rfl h hv) _
  obtain ⟨Z,v,l⟩ := u _ hk Y L G C₀ E (t.trans_le h) field j (radius n)
    (by rw [N,f]; exact r)
  refine ⟨Z,v,?_⟩
  intro a ha
  rw [l (sub.symm ▸ ha),a₁ j a ha,b]


end
end CoulombR12.Comparison
