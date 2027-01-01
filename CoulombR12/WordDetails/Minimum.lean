import CoulombR12.WordBounds.Theorem

/-! Attainment of the repeat moment and its exact threshold on two histories. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WordDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open Repeat Sync Coordinates Passages
variable {n m J R : ℕ} {V : Type} [Fintype V] {G : SimpleGraph V}
    {B : VlasovBackground} {P Q : GroupSystem n} {N A C a b T : ℝ} {r q : ℝ → ℝ}

/-- Extract the real minimum from the minimization argument in
CoulombR3.Section3.minimum_cost, before changing to a nonnegative integral. -/
theorem attained {K s : ℝ} (hn : 0 < N) (hk : 0 ≤ K) (hs : 0 ≤ s)
    (hr : Regular s r) (hq : Regular s q) :
    ∃ z ∈ Icc 0 s, cost K N s r q = moment K N s r q z ∧
      ∀ y, moment K N s r q z ≤ moment K N s r q y := by
  let k := fun t => secantKernel K N (r t) (q t)
  have ck : ContinuousOn k (Icc 0 s) := Repeat.continuous hn hr hq K
  have kn (t) (ht : t ∈ Icc 0 s) : 0 ≤ k t := by
    unfold k secantKernel
    positivity [hr.pos t ht,hq.pos t ht]
  have ig (z : ℝ) : IntegrableOn (fun t => |t-z| * k t) (Icc 0 s) :=
    (((continuous_id.sub continuous_const).abs.continuousOn).mul ck).integrableOn_compact isCompact_Icc
  have cm : ContinuousOn (moment K N s r q) (Icc 0 s) := by
    apply continuousOn_of_dominated (bound:=fun t => s * k t)
      (fun z _ => (ig z).aestronglyMeasurable) _
      ((continuousOn_const.mul ck).integrableOn_compact isCompact_Icc)
    · exact Filter.Eventually.of_forall fun t => by fun_prop
    intro z hz
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=s))] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (kn t ht))]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [ht.1,hz.2],by linarith [ht.2,hz.1]⟩) (kn t ht)
  obtain ⟨z,hz,mn⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs) cm
  have eq : cost K N s r q = moment K N s r q z := by
    refine le_antisymm (cost_le hn hk hr hq z) (le_ciInf fun y => ?_)
    let x := max 0 (min y s)
    have hx : x ∈ Icc 0 s := ⟨le_max_left ..,max_le hs (min_le_right ..)⟩
    apply le_trans (mn hx)
    apply setIntegral_mono_on (ig x) (ig y) measurableSet_Icc
    intro t ht
    apply mul_le_mul_of_nonneg_right _ (kn t ht)
    unfold x
    rw [abs_le]
    constructor <;> cases le_total y 0 <;> cases le_total y s <;>
      simp_all only [max_def,min_def] <;> split_ifs <;> linarith [ht.1,ht.2,le_abs_self (t-y),neg_le_abs (t-y)]
  exact ⟨z,hz,eq,fun y => eq ▸ cost_le hn hk hr hq y⟩

lemma exponents (w : Coordinates.Range) :
    w.σ = w.p.chi/5 ∧ w.p.chi = w.p.nu/1000 ∧ w.σ = w.p.nu/5000 := by
  exact ⟨rfl,rfl,by change w.p.nu/1000/5 = _;ring⟩

theorem regular_iff (T : Twin P Q) (w : Coordinates.Range) (A : Graph.Settings)
    (B : VlasovBackground) (e : Sym2 (Fin n)) :
    let u := Centres.l T e
    let v := Centres.rgt T e
    let f := fun z : ℝ => ∫ t in Icc (0:ℝ) (duration P Q),
      |t-z| * secantKernel 2 n (Repeat.radius u t) (Repeat.radius v t)
    e ∈ ExteriorBounds.regular T B w A ↔
      ¬ Marks.marked B A.ψ u ∧ ∃ z ∈ Icc 0 (duration P Q),
        Marks.moment 2 u v = f z ∧ (∀ y, f z ≤ f y) ∧ f z ≤ (n:ℝ)^(-w.σ) := by
  intro u v f
  obtain ⟨z,hz,eq,mn⟩ := attained T.l.positive (by norm_num : (0:ℝ) ≤ 2) T.ha
    (regular u T.l.zero (min_le_left ..)) (regular v T.r.zero (min_le_right ..))
  have E : Marks.moment 2 u v = f z := by rw [Marks.moment,T.l.size];exact eq
  constructor
  · rintro ⟨off,bound⟩
    exact ⟨off,z,hz,E,mn,E ▸ bound⟩
  · rintro ⟨off,y,_,ey,_,bound⟩
    exact ⟨off,ey.trans_le bound⟩

end
end CoulombR12.WordDetails
