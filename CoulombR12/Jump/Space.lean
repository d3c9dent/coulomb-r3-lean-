import CoulombR12.Fork.Pins

/-! The spatial law of the incoming phase outside the variational bad set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
variable {σ : ℝ} {k : Fork.Leg P}

def good (k : Fork.Leg P) (σ R δ : ℝ) :=
  {u : R3 | δ ≤ ‖u‖ ∧ ‖u‖ ≤ R ∧ (σ,u) ∉ Fork.critical k (2*δ)}

theorem good_meas (k : Fork.Leg P) (σ R δ : ℝ) : MeasurableSet (good k σ R δ) :=
  (measurableSet_le measurable_const measurable_id.norm).inter
    ((measurableSet_le measurable_id.norm measurable_const).inter
    ((Fork.critical_meas _ _).compl.preimage (measurable_const.prodMk measurable_id)))

theorem incoming (k : Fork.Leg P) (h : σ ∈ Icc 0 T) :
    Continuous (fun u => k.parent u σ) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨_,_,_,_,d,_⟩ := k.parent_variational u
  exact (d σ h).1.continuousAt.prodMk_nhds (d σ h).2.continuousAt

def near (k : Fork.Leg P) (σ R δ p : ℝ) (y : R3) :=
  good k σ R δ ∩ {u : R3 | dist (k.parent u σ).1 y ≤ p}

theorem near_meas (k : Fork.Leg P) (h : σ ∈ Icc 0 T) (R δ p : ℝ) (y : R3) :
    MeasurableSet (near k σ R δ p y) :=
  (good_meas _ _ _ _).inter
    (measurableSet_le ((incoming k h).fst.dist continuous_const).measurable measurable_const)

theorem space (k : Fork.Leg P) (h : σ ∈ Icc 0 T)
    (dp : 0 < δ) (du : δ ≤ 1) (rn : 0 ≤ R) (pp : 0 < p) (y : R3) :
    roughPinVelocityLaw R (near k σ R δ p y) ≤
      ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (Fork.price (Fork.remainder P) R * p^3 / δ^6) := by
  have u := Fork.velocity_restrict R dp (near k σ R δ p y)
  have b : near k σ R δ p y ⊆ {v : R3 | δ ≤ ‖v‖ ∧ ‖v‖ ≤ R} :=
    fun _ g => ⟨g.1.1,g.1.2.1⟩
  rw [Measure.restrict_apply (near_meas k h _ _ _ _),inter_eq_self_of_subset_left b,
    smul_apply,smul_eq_mul] at u
  refine u.trans (mul_le_mul_right ?_ _)
  refine Fork.good_volume (f:=fun v => (k.parent v σ).1) (w:=y) ?_
    (Fork.remainder_nn P (h.1.trans h.2)) dp du rn pp (fun _ g => g.1.2.1)
    (fun _ g e => g.1.2.2 ⟨h,e⟩) (fun _ g => g.2)
  intro v w
  obtain ⟨_,_,_,_,d,_⟩ := k.parent_variational v
  exact k.parent_taylor h v w (d σ h).1.differentiableAt.hasFDerivAt


end
end CoulombR12.Jump
