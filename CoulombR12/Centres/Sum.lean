import CoulombR12.Centres.Local

/-! A common finite cover pays for the nearest-centre moment, even when the two stopping times differ. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Centres
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open Repeat Sync Repetition
variable {V E : Type} {J : ℕ} {s N C L : ℝ}
open Passages Angles
variable {B : VlasovBackground} {D : Calibration B} {u v Q R M : ℝ} {f g : ℝ → ℝ}
    {n : ℕ} {P : GroupSystem n} {e : LocalEdge P}

private lemma cover_sum {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (r : Finset β) (t : β → Set α) (k : α → ℝ≥0∞) :
    (∫⁻ x in ⋃ i ∈ r, t i, k x ∂μ) ≤ ∑ i ∈ r, ∫⁻ x in t i, k x ∂μ := by
  induction r using Finset.induction_on with
  | empty => simp
  | @insert i r hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (lintegral_union_le k (t i) _).trans (add_le_add le_rfl ih)


variable (a : Good D N u Q f) (b : Good D N v R g)
    (su : s ≤ u) (sv : s ≤ v)

include a b su sv

theorem covered (m : 1 ≤ M) :
    ∃ p : Model (Pruning.cells B), p.factor = M ∧ p.pivot = 0 ∧
      (∫⁻ t in Icc 0 s, ENNReal.ofReal (p.closest t) * wordKernel 2 N s f g t) ≤
        ENNReal.ofReal ((Pruning.cells B : ℝ)*unit D) := by
  let I (i : ℕ) := Icc 0 s ∩ block (cell B.T B.L0) i
  choose z eq using uniform a b su sv
  let p : Model (Pruning.cells B) := ⟨0,M,m,fun i => z i.val⟩
  let F := Finset.range (Pruning.cells B)
  let k := fun t => ENNReal.ofReal (p.closest t) * wordKernel 2 N s f g t
  have sub : Icc 0 s ⊆ ⋃ i ∈ F, I i := by
    intro t ht
    obtain ⟨i,l,g⟩ := cover (su.trans a.law.st) a.law.lp ht
    exact mem_iUnion₂.mpr ⟨i,l,ht,g⟩
  refine ⟨p,rfl,rfl,(lintegral_mono_set (f:=k) sub).trans ((cover_sum F I k).trans ?_)⟩
  calc
    _ ≤ ∑ _i ∈ F, ENNReal.ofReal (unit D) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have h : MeasurableSet (I i) := measurableSet_Icc.inter measurableSet_Icc
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal (eq i))
      rw [← fee_eq a b su sv h inter_subset_left]
      exact setLIntegral_mono' h fun t _ => mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (p.near t ⟨i,Finset.mem_range.mp hi⟩)) _
    _ = _ := by simp [F,ENNReal.ofReal_mul,nsmul_eq_mul]

theorem marked (m : 1 ≤ M) (sp : 0 ≤ s) (x : peak N Q f u ≤ M) (y : peak N R g v ≤ M) :
    ∃ p : Model (Pruning.cells B),
      p.extra (wordKernel 2 N s f g) s ≤ ENNReal.ofReal (totalC D) ∧
      p.keep (wordKernel 2 N s f g) (Icc 0 s) ≤
        ENNReal.ofReal (massC D * M^(Pruning.cells B+1)) := by
  obtain ⟨p,h,l,c⟩ := covered a b su sv m
  have k := (minimum_cost a.law.count (by norm_num : (0:ℝ) ≤ 2) sp (a.sub su) (b.sub sv)).1
  have mn := zero_le_one.trans m
  have mass : (∫⁻ t in Icc 0 s, wordKernel 2 N s f g t) ≤ ENNReal.ofReal (massC D * p.factor) := by
    refine (Diagonal.kernel_mass a.law.count (a.sub su) (b.sub sv)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [h,massC]
    linarith only [a.mass su mn x,b.mass sv mn y]
  exact ⟨p,Model.extra_bound l (su.trans (a.law.st.trans B.hT_le_one)) (mass_pos D).le
    (by positivity [unit_pos D]) k mass c,by rw [← h]; exact Model.keep_bound mass⟩

end
end CoulombR12.Centres
