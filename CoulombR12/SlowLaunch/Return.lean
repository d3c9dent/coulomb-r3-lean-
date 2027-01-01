import CoulombR12.SlowLaunch.Variation

/-! At fixed launch time pull the path of the target back to a curve of candidate velocities. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SlowLaunch
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
open scoped Interval
attribute [local irreducible] Density.move
variable {T a b t s u C D r p N R δ B : ℝ} {P : Density T}
    {v w : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {A : ℝ → ℝ}

def back (P : Density T) (X Y : ℝ → PhasePoint) (a t : ℝ) :=
  (P.move t a (Y t)).2 - (X a).2

lemma forward (c : Follows P Y D A) (h : a ∈ Icc 0 T)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (st : s ≤ t) :
    dist (back P X Y a s) (back P X Y a t) ≤ growth P * (A t - A s) := by
  have i := ((P.move_lipschitz ht h).dist_le_mul (P.move s t (Y s)) (Y t)).trans
    (mul_le_mul_of_nonneg_left (c.2 _ hs _ ht st) (growth_pos _).le)
  rw [P.move_comp hs ht h,Prod.dist_eq] at i
  rw [back,back,dist_sub_right]
  exact (le_max_right ..).trans i

lemma local_back (c : Follows P Y D A) (h : a ∈ Icc 0 T)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (u : |A t - A s| ≤ r) :
    dist (back P X Y a s) (back P X Y a t) ≤ growth P * r := by
  rcases le_total s t with st|st
  · exact (forward c h hs ht st).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans u) (growth_pos _).le)
  rw [dist_comm]
  rw [abs_sub_comm] at u
  exact (forward c h ht hs st).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans u) (growth_pos _).le)

def meet (P : Density T) (X Y : ℝ → PhasePoint) (r : ℝ) : Set Launch :=
  {l | l.1 ∈ Icc 0 T ∧ ∃ t ∈ Icc 0 T,
    dist (P.move l.1 t (Probe.origin X 0 l.1 l.2)) (Y t) ≤ r}

lemma back_close (h : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (near : dist (P.move a t (Probe.origin X 0 a v)) (Y t) ≤ r) :
    dist v (back P X Y a t) ≤ growth P * r := by
  have i := ((P.move_lipschitz ht h).dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left near (growth_pos _).le)
  rw [P.inverse_move h ht,Prod.dist_eq,Probe.origin_eq] at i
  rw [back,dist_eq_norm,sub_sub_eq_add_sub,←dist_eq_norm]
  exact (le_max_right ..).trans i

lemma measurable (P : Density T) (x : Continuous X) (y : Continuous Y) (r : ℝ) :
    MeasurableSet (meet P X Y r) := by
  let z := fun l : Launch => Probe.origin X 0 l.1 l.2
  have c : Continuous z := ((Fork.base_cont x 0).comp continuous_fst).add
    (continuous_const.prodMk continuous_snd)
  let S := {w : Launch × Icc (0:ℝ) T | dist (P.move w.1.1 w.2.val (z w.1)) (Y w.2.val) ≤ r}
  have m : IsClosed S :=
    isClosed_le ((P.move_cont continuous_fst.fst (continuous_subtypeVal.comp continuous_snd)
      (c.comp continuous_fst)).dist (y.comp (continuous_subtypeVal.comp continuous_snd))) continuous_const
  have e : meet P X Y r = Prod.fst ⁻¹' Icc 0 T ∩ Prod.fst '' S := by
    ext l
    constructor
    · rintro ⟨h,t,b,v⟩
      exact ⟨h,(l,⟨t,b⟩),v,rfl⟩
    rintro ⟨h,⟨w,t⟩,v,rfl⟩
    exact ⟨h,t,t.property,v⟩
  rw [e]
  exact (measurableSet_Icc.preimage measurable_fst).inter
    (isClosedMap_fst_of_compactSpace _ m).measurableSet

end
end CoulombR12.SlowLaunch
