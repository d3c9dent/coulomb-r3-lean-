import CoulombR12.Passages.Individual

/-! Equation passage:eq:both. Apply the retained-set argument to
different dates on the two endpoints. The retained sets and constants
are those of ATG Section2.LocalBulk. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages

namespace Individual

private theorem localPhysical_sim {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {outcome : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S outcome s P) {i j : Fin N} (hij : i ≠ j) :
    P.sim i j := by
  obtain ⟨_, _, _, _, _, _, hcls, _⟩ := hP
  exact ⟨by rw [hcls], hij⟩

private theorem localPhysical_sep {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {outcome : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S outcome s P) {i j : Fin N} (hij : i ≠ j)
    (t : ℝ) (ht : t ∈ Icc 0 P.t₁) : 0 < P.r i j t :=
  P.hsep i j (localPhysical_sim hP hij).1 hij t (by simpa only [hP.2.2.1] using ht)

private noncomputable def localRetained {N : ℕ} (G : SimpleGraph (Fin N))
    (i j : Fin N) : Finset (Fin N) :=
  insert j (bulkStrongNeighbors G i)

private theorem localRetained_admissible {N K : ℕ} (G : SimpleGraph (Fin N))
    (hcomp : ∀ i, (bulkStrongComponent G i).card ≤ K)
    {i j : Fin N} (hij : i ≠ j) :
    IsBulkAdmissible G K i (localRetained G i j) ∧ (localRetained G i j).card ≤ K := by
  have hself : i ∈ bulkStrongComponent G i := by simp [bulkStrongComponent]
  have hsub : bulkStrongNeighbors G i ⊆ (bulkStrongComponent G i).erase i := by
    intro l hl
    have hal : G.Adj i l := (Finset.mem_filter.mp hl).2
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hal).symm,
      (mem_bulkStrongComponent G i l).mpr hal.reachable⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hself] at hcard
  have hret := (Finset.card_insert_le j (bulkStrongNeighbors G i))
  have hp : 0 < (bulkStrongComponent G i).card := Finset.card_pos.mpr ⟨_, hself⟩
  have hretK : (localRetained G i j).card ≤ K := by
    unfold localRetained
    have := hcomp i
    omega
  have hK : 0 < K := hp.trans_le (hcomp i)
  refine ⟨⟨?_, ?_, by omega⟩, hretK⟩
  · simp [localRetained, bulkStrongNeighbors, hij]
  · intro l hl
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)

private theorem localIncident_weight {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {outcome : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S outcome s P) (hN3 : 3 ≤ N)
    {A₀ Tbar W : ℝ} (hA₀ : 0 < A₀) (hTbar : 0 < Tbar)
    (e : LocalEdge P) {i l : Fin N} (hi : i = e.left ∨ i = e.right)
    (hil : i ≠ l) (hl : l ≠ e.left ∧ l ≠ e.right)
    (hweight : ∀ f : LocalEdge P, e.Adj f → (f.omega B.T Tbar A₀).real univ ≤ W) :
    P.totalWeight i l B.T A₀ ≤ W := by
  have hN3P : 3 ≤ P.N := by rw [hP.2.2.2.2.1]; exact_mod_cast hN3
  have hs : P.t₁ ≤ B.T := hP.2.2.2.1 ▸ hP.2.1
  have hreal (f : LocalEdge P) :
      (f.omega B.T Tbar A₀).real univ = P.totalWeight f.left f.right B.T A₀ :=
    P.pulseWeightMeasure_real_univ _ _ hP.2.2.1 f.property.2
      (localPhysical_sep hP f.property.2.2) B.hT hTbar hA₀ hN3P hs
  rcases lt_or_gt_of_ne hil with h | h
  · let f : LocalEdge P := ⟨(i,l), h, localPhysical_sim hP hil⟩
    have hadj : e.Adj f := by
      refine ⟨?_, ?_⟩
      · intro hef
        have hh : e.right = l := congrArg LocalEdge.right hef
        exact hl.2 hh.symm
      · rcases hi with hi | hi
        · exact Or.inl hi.symm
        · exact Or.inr (Or.inr (Or.inl hi.symm))
    exact (hreal f).symm.le.trans (hweight f hadj)
  · let f : LocalEdge P := ⟨(l,i), h, localPhysical_sim hP hil.symm⟩
    have hadj : e.Adj f := by
      refine ⟨?_, ?_⟩
      · intro hef
        have hh : e.left = l := congrArg LocalEdge.left hef
        exact hl.1 hh.symm
      · rcases hi with hi | hi
        · exact Or.inr (Or.inl hi.symm)
        · exact Or.inr (Or.inr (Or.inr hi.symm))
    rw [P.totalWeight_symm i l]
    exact (hreal f).symm.le.trans (hweight f hadj)

theorem retained {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {outcome : Ω}
    {s : ℝ} {P : GroupSystem N} (hP : IsPhysicalSystem B S outcome s P)
    {t : ℝ} (ht : t ∈ Icc 0 s) {i j : Fin N} {A : Finset (Fin N)}
    (hi : i ∉ A) (hj : j ∈ A) :
    ‖g B P i j t‖ ≤ ‖bulkRemainderIntegral B P i A t‖ +
      ∑ l ∈ A.erase j, P.I_int i l (Icc 0 t) := by
  unfold g
  have heq := bulkRemainderIntegral_eq_add_of_subset hP i (Finset.singleton_subset_iff.mpr hj) hi ht
  have hfilter : A.filter (fun l => l ∉ ({j} : Finset (Fin N))) = A.erase j := by
    ext l
    simp [and_comm]
  rw [hfilter] at heq
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    (norm_integral_bulkPairForce_sum_le hP i (A.erase j)
      (fun h => hi (Finset.mem_of_mem_erase h)) ht.1 ht.2))

theorem both {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {outcome : Ω} {s : ℝ}
    {P : GroupSystem N} (hP : IsPhysicalSystem B S outcome s P)
    {β A₀ Tbar R W : ℝ} (hN3 : 3 ≤ N) (hA₀ : 0 < A₀) (hTbar : 0 < Tbar)
    {G : SimpleGraph (Fin N)}
    (hcomp : ∀ i, (bulkStrongComponent G i).card ≤ bulkK0 β)
    (hgroups : ∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn B P s (bulkKStar β) U)
    (hrem : ∀ i A, IsBulkAdmissible G (bulkK0 β) i A → ∀ t ∈ Icc 0 s,
      ‖bulkRemainderIntegral B P i A t‖ ≤ R)
    (e : LocalEdge P) (hweight : ∀ f : LocalEdge P, e.Adj f →
      (f.omega B.T Tbar A₀).real univ ≤ W) :
    signal B e P.t₁ ≤
      2 * R + (2 * (bulkK0 β : ℝ) * bulkTraceConst B β) *
        Real.sqrt (A₀ * Real.log P.N * W / P.N) := by
  apply (signal_le hP e (hP.1.trans_eq hP.2.2.2.1.symm) le_rfl).mpr
  intro x hx y hy
  let i := e.left
  let j := e.right
  let A := localRetained G i j
  let A' := localRetained G j i
  have hij : i ≠ j := e.property.2.2
  obtain ⟨hi, hAi⟩ := localRetained_admissible G hcomp hij
  obtain ⟨hj, hAj⟩ := localRetained_admissible G hcomp hij.symm
  have hji : j ∈ A := Finset.mem_insert_self _ _
  have hij' : i ∈ A' := Finset.mem_insert_self _ _
  have hx' : x ∈ Icc 0 s := hP.2.2.2.1 ▸ hx
  have hy' : y ∈ Icc 0 s := hP.2.2.2.1 ▸ hy
  have hbound := add_le_add (retained hP hx' hi.1 hji) (retained hP hy' hj.1 hij')
  have hN3P : 3 ≤ P.N := by rw [hP.2.2.2.2.1]; exact_mod_cast hN3
  have hLog := log_pos_of_three_le hN3P
  let cap := bulkTraceConst B β * Real.sqrt (A₀ * Real.log P.N * W / P.N)
  have hcap : 0 ≤ cap := mul_nonneg (bulkTraceConst_pos B β).le (Real.sqrt_nonneg _)
  have hind (t : ℝ) (ht : t ∈ Icc 0 P.t₁) (r l : Fin N) (hr : r = i ∨ r = j) (hrl : r ≠ l) (hl : l ≠ i ∧ l ≠ j) :
      P.I_int r l (Icc 0 t) ≤ cap := by
    have hI := (localPair_trace_of_bulk hP hN3 hA₀ hgroups hrl ht).2
    have hw := localIncident_weight hP hN3 hA₀ hTbar e hr hrl hl hweight
    exact hI.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) P.hN.le))
      (bulkTraceConst_pos B β).le)
  have hsum (t : ℝ) (ht : t ∈ Icc 0 P.t₁) (r l : Fin N) (U : Finset (Fin N)) (hr : r = i ∨ r = j)
      (hU : r ∉ U) (hcard : U.card ≤ bulkK0 β)
      (hf : ∀ k ∈ U.erase l, k ≠ i ∧ k ≠ j) :
      (∑ k ∈ U.erase l, P.I_int r k (Icc 0 t)) ≤ (bulkK0 β : ℝ) * cap := by
    calc
      _ ≤ ∑ _ ∈ U.erase l, cap :=
        Finset.sum_le_sum fun k hk => hind t ht r k hr
          (fun he => hU (he ▸ Finset.mem_of_mem_erase hk)) (hf k hk)
      _ = ((U.erase l).card : ℝ) * cap := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le.trans hcard) hcap
  have ha := hsum x hx i j A (Or.inl rfl) hi.1 hAi fun k hk =>
    ⟨by rintro rfl; exact hi.1 (Finset.mem_of_mem_erase hk), (Finset.mem_erase.mp hk).1⟩
  have hb := hsum y hy j i A' (Or.inr rfl) hj.1 hAj fun k hk =>
    ⟨(Finset.mem_erase.mp hk).1, by rintro rfl; exact hj.1 (Finset.mem_of_mem_erase hk)⟩
  have haR := hrem i A hi x hx'
  have hbR := hrem j A' hj y hy'
  refine hbound.trans ?_
  calc
    _ ≤ (R + (bulkK0 β : ℝ) * cap) + (R + (bulkK0 β : ℝ) * cap) :=
      add_le_add (add_le_add haR ha) (add_le_add hbR hb)
    _ = _ := by dsimp [cap]; ring
end Individual
end Passages
end
end CoulombR12
