import CoulombR12.TwoDetails.Occupied
import CoulombR12.PairKernel.Tight

/-! Attain q* on exactly [0,s]. All signed-time occupation costs use this value, and the same minimizing time compares the two velocity scales on an isolated edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TwoDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles TwoChords Lag
open TwoChords.Residence (base thin thick reserve equivalent)
open Asymptotics
open CoulombR12.Tree (μ₀ μ₁)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n : ℕ} {N a b ℓ x y u v τ ξ δ q r R L K C D E β ψ T p Q G M ε μ σ t s : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint}

open PairKernel
variable {F : FlowData a σ} {cal : Calibration F.base} {A : Graph.Settings}

def minimum (e : LocalEdge P) (s q : ℝ) :=
  (∃ t ∈ Icc 0 s, P.qScale e.left e.right t = q) ∧ ∀ t ∈ Icc 0 s, q ≤ P.qScale e.left e.right t

theorem realized {B : VlasovBackground} {U : Calibration B}
    (h : Facts B w A U P) (hs : s ∈ Icc 0 P.t₁) (e : LocalEdge P) :
    ∃ q : ℝ, minimum e s q ∧ P.N^(-(1/3:ℝ)) ≤ q ∧ q ≤ e.initialScale := by
  have sub : Icc 0 s ⊆ Icc 0 P.t₁ := Icc_subset_Icc_right hs.2
  have c := (P.qScale_continuousOn e.property.2).mono
    (show Icc 0 s ⊆ P.J by rw [GroupSystem.J,h.setup.h0];exact sub)
  obtain ⟨t,m,p⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs.1) c
  exact ⟨_,⟨⟨t,m,rfl⟩,fun y y₀ => p y₀⟩,h.lower _ _ e.property.2.2 _ (sub m),
    p (left_mem_Icc.mpr hs.1)⟩

theorem actual (h : Facts F.base w A cal P) (hs : s ∈ Icc 0 P.t₁)
    (a₁ : Admit a P E μ e.left X) (a₂ : Admit a P E μ e.right Y)
    (eq : equivalent P e.left e.right) (ek : 1 ≤ E) (q₀ : minimum e s q)
    (d : thick μ P.N ≤ δ) :
    ENNReal.ofReal (thin μ P.N) * peak (Icc (-a) s) (thin μ P.N) δ X Y ≤
      ENNReal.ofReal (price (Residence.shellC F.base w.β) E / q) := by
  have pos : 0 < q := by
    obtain ⟨t,ht,rfl⟩ := q₀.1
    exact (Real.rpow_pos_of_pos P.hN _).trans_le
      (h.lower _ _ e.property.2.2 _ ⟨ht.1,ht.2.trans hs.2⟩)
  have bt := thin_pos P.hN μ
  have sub : Icc (-a) s ⊆ Icc (-a) P.t₁ := Icc_subset_Icc_right hs.2
  have u := occupied F h.shell (Residence.shellC_pos ..) e.property.2.2 ek pos q₀.2 eq hs.1
    a₁.near a₂.near hs.2 (a₁.cont.mono sub) (a₂.cont.mono sub) bt
    ((thick_pos P.hN μ).trans_le d) d
  refine (mul_le_mul' le_rfl u).trans_eq ?_
  rw [←ENNReal.ofReal_mul bt.le]
  congr 1
  field_simp

theorem comparable {B : VlasovBackground} {U : Calibration B}
    (app : U.Applies e) (hs : s ∈ Icc 0 P.t₁) (m : minimum e s q)
    (bin : Aligned U K e Q) :
    e.initialScale / U.Cq ≤ q ∧ q ≤ e.initialScale ∧
    Q ≤ gain U K * (U.Cq * q) ∧ q ≤ gain U K * Q := by
  have r := m.2 0 (left_mem_Icc.mpr hs.1)
  have l : e.initialScale/U.Cq ≤ q := by
    obtain ⟨t,h,rfl⟩ := m.1
    exact (same app (show VelocityTest.name e = s(e.left,e.right) from rfl)
      ⟨h.1,h.2.trans hs.2⟩).1
  have c := zero_lt_one.trans_le U.cq
  have gp : 0 < gain U K := lt_of_not_ge fun d =>
    bin.qp.not_ge (bin.left.trans (mul_nonpos_of_nonpos_of_nonneg d
      (show 0 ≤ e.initialScale by
        obtain ⟨f,h,_⟩ := app
        exact h ▸ f.hQ.le)))
  refine ⟨l,r,bin.left.trans (mul_le_mul_of_nonneg_left ?_ gp.le),r.trans bin.right⟩
  rw [mul_comm]
  exact (div_le_iff₀ c).mp l

end
end CoulombR12.TwoDetails
