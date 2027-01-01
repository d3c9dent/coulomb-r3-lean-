import CoulombR12.CutWindow.Negative

/-! A finite time cover sums the short-lag bounds independently of N. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutWindow
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
open CoulombR3.Section3 CoulombR3.Section2.Background
open TreeVolume (pre free bridge bridgeScale bridgeReach spanR infR boundsR)
open RelativeDate (width scale)
open KeplerVolume (Sample)
open Coordinates.Range (Branch)
open Volume (paired tagged laws)
open FirstEquality (power power_plus power_le)
attribute [local irreducible] Density.move
variable {n : ℕ} {N T a c R p q Q v τ C d L M : ℝ} {z : PhasePoint} {u : RoughPin}
    {B : VlasovBackground} {F : FlowData a T} {A : Graph.Settings}
    {w : Coordinates.Range} {cal : Calibration B} {H : Full n}
    {br : Branch H} {j : TreeVolume.Ed br} {J : Set (Sym2 (Fin n))}
    {sh : Volume.Shell br} {Y : Set Sample} {K : ℝ≥0∞}
    {W : Returns.Weights} {S : Returns.Threshold W (Initial.law F.extended)}
    {U : Returns.Force T} {o : Bool}
open Returns (Force growth growth_one growth_pos)
open scoped Interval
open PinMoment (pin)
attribute [local irreducible] Force.go
variable {P : Density T} {s t r b : ℝ} {x y : PhasePoint}
    {V : Force T} {ve : R3} {D : ℝ}
    (st : s ∈ Icc 0 T) (tt : t ∈ Icc 0 T)
    (qp : 0 < q) (rp : 0 < r) (rq : r ≤ q)

lemma small_set (E : Set ℝ)
    (l : ∀ s ∈ E, ∀ t ∈ E, |t-s| ≤ r) :
    volume E ≤ ENNReal.ofReal (2*r) := by
  rcases E.eq_empty_or_nonempty with h|⟨s,m⟩
  · simp [h]
  have a : E ⊆ Icc (s-r) (s+r) := by
    intro t ht
    obtain ⟨x,y⟩ := abs_le.mp (l s m t ht)
    exact ⟨by linarith,by linarith⟩
  exact (measure_mono a).trans_eq (by rw [Real.volume_Icc];congr 1;ring)

def Packing (P : Density T) (C : ℝ) :=
  1 ≤ C ∧ ∀ (E : Set ℝ) (r : ℝ), 0 ≤ r → E ⊆ Icc (-1) T →
    (∀ s ∈ E, ∀ t ∈ E, s ≤ 0 → t ≤ 0 → |t-s| ≤ r) →
    (∀ s ∈ E, ∀ t ∈ E, 0 ≤ s → 0 ≤ t → |t-s| ≤ step P → |t-s| ≤ r) →
    volume E ≤ ENNReal.ofReal (C*r)

lemma pack (P : Density T) : ∃ C, Packing P C := by
  let J (s : ℝ) := ball s (step P/2)
  have m : Icc 0 T ⊆ ⋃ a, J a := fun x _ =>
    mem_iUnion.mpr ⟨x,mem_ball_self (half_pos (step_pos P))⟩
  obtain ⟨S,h⟩ := isCompact_Icc.elim_finite_subcover J (fun _ => isOpen_ball) m
  refine ⟨2+S.card*2,by linarith [Nat.cast_nonneg (α:=ℝ) S.card],?_⟩
  intro E r rp sub l u
  let A (a : ℝ) := (E ∩ Icc 0 T) ∩ J a
  have union : E ⊆ E ∩ Iic 0 ∪ ⋃ a ∈ S, A a := by
    intro t ht
    rcases le_total t 0 with a|a
    · exact .inl ⟨ht,a⟩
    have b : t ∈ Icc 0 T := ⟨a,(sub ht).2⟩
    obtain ⟨i,m,g⟩ := mem_iUnion₂.mp (h b)
    exact .inr (mem_iUnion₂.mpr ⟨i,m,⟨ht,b⟩,g⟩)
  have k (a : ℝ) : volume (A a) ≤ ENNReal.ofReal (2*r) := by
    apply small_set _
    rintro s ⟨⟨e,p⟩,j⟩ t ⟨⟨f,q⟩,i⟩
    apply u _ e _ f p.1 q.1
    rw [←Real.dist_eq]
    exact (dist_triangle_right t s a).trans (by linarith [mem_ball.mp j,mem_ball.mp i])
  refine ((measure_mono union).trans (measure_union_le ..)).trans ?_
  have b := small_set (E ∩ Iic 0) (fun s e t f => l s e.1 t f.1 e.2 f.2)
  refine (add_le_add b ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum (fun i _ => k i)))).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul
    (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end
end CoulombR12.CutWindow
