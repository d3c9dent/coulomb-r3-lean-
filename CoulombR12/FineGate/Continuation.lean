import CoulombR12.FineGate.Gate

/-! The genuine flight of the target extends inside the fine class. The launch passes the unconditional fine test on this same stopped prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FineGate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
open Comparison (monitor Check Represents Grouped region)
open LaunchTest (fine tolerance)
attribute [local irreducible] Density.move
variable {n k m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ}
    {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {P : GroupSystem n} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {D₀ Z : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {H : SimpleGraph (Fin n)} {i j : Fin n}
    (chk : Check F S c d D 0 n)
    (tr : Stopped F w A D₀ Z Λ (monitor F S c d D m n) hn hc x)
    (repr : Represents F k D m) (gr : Grouped F k P H)

theorem continuation {B : GroupSystem n} {k₀ : ℕ} (u : Represents F k₀ D m) (g : Grouped F k₀ B H)
    (f : B.N = n) (h : B.t₁ ≤ T) (i : Fin n) :
    ∃ Z ∈ good F.toDensity D (fine n) m, EqOn Z (B.x i) (Icc 0 B.t₁) := by
  obtain ⟨k,e,Y,_,hk,beg,z,t,N,L,C₀,E,G,_,a₁,_,_,p⟩ :=
    g (bulkStrongComponent H i ∪ bulkStrongComponent H i) ⟨i,i,rfl⟩
  obtain ⟨j,b⟩ := (beg i).mp (Finset.mem_union_left _ (self_mem_bulkStrongComponent H i))
  have sub : Y.J = Icc 0 B.t₁ := by rw [GroupSystem.J,z,t]
  have field (w) (v) (hv : v ∈ Y.J) : Y.F w v = selfField F.f v (Y.x w v) := by
    rw [p]
    rw [sub] at hv
    exact F.e_eq (Icc_subset_Icc le_rfl h hv) _
  obtain ⟨Z,v,l⟩ := u _ hk Y L G C₀ E (t.trans_le h) field j (fine n)
    (by rw [N,f]; exact le_rfl)
  refine ⟨Z,v,?_⟩
  intro a ha
  rw [l (sub.symm ▸ ha),a₁ j a ha,b]


def Pass (chk : Check F S c d D 0 n) (m : ℕ) (P : GroupSystem n) (i j : Fin n) :=
  ∃ Z : ℝ → R3, Continuous Z ∧ Branch.Speed Z T D ∧ EqOn Z (P.x j) (Icc 0 P.t₁) ∧
    (gate chk m).Prefix (clamp P i) 0 Z P.t₁

include tr repr gr in
lemma permit (chk : Check F S c d D 0 n) (i j : Fin n) : Pass chk m P i j := by
  obtain ⟨Z,h,e⟩ := continuation repr gr tr.setup.size tr.first.mem.2 j
  refine ⟨Z,Z.continuous,?_,e,tr.first.mem,⟨LaunchTest.actual F.origin.2 i x,?_,(tr.launch i).1⟩,
    Z,h,?_⟩
  · intro s _ t _
    simpa only [dist_eq_norm,Real.norm_eq_abs] using h.1.2 s t
  · intro t ht
    rw [tr.actual i ht,clamp_eq i ht]
    change dist (P.x i t + 0) (P.x i t) ≤ 0
    simp
  intro t _
  exact (dist_self _).le

end
end CoulombR12.FineGate
