import CoulombR12.Initial.Radii

/-! A fast forecast is a pair of visits by the *same* initial phases.
Its activation and all restrictions are independent of the physical stop. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}

open Passages Returns
open CoulombR3.Section2.Background
variable {T R d η ε g : ℝ} {F : FlowData a T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

def background (F : FlowData a T) := F.extended.toVlasovBackground
def lag (F : FlowData a T) := cell T (background F).L0 / 2
def forecast (F : FlowData a T) (N ψ : ℝ) (K : Set PhasePoint) :=
  {z : Pair | z.1 ∈ K ∧ z.2 ∈ K ∧ cutoff N ψ < Passages.Marks.speed N z.1 z.2 ∧
    mark (background F) N ψ z.1 z.2}

def slice (F : FlowData a T) (N ψ : ℝ) (K : Set PhasePoint) (Q : ℝ) :=
  {z ∈ forecast F N ψ K | Q ≤ Passages.Marks.speed N z.1 z.2 ∧
    Passages.Marks.speed N z.1 z.2 < 2*Q}

theorem ends (F : FlowData a T) : 0 ≤ T := F.origin.2

theorem lag_pos (F : FlowData a T) : 0 < lag F :=
  half_pos (cell_spec (background F).hT (background F).hL0).1

theorem reference (F : FlowData a T) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    (background F).Φ t z = F.toDensity.move 0 t z := by
  change F.Φ t z = _
  rw [F.eval ht,F.toDensity.move_eq F.origin ht]
  rfl

theorem measured {z : Pair} (h : visit (background F) N p ψ z.1 z.2 t)
    (n : 0 < N) (q : 0 < Q) (l : Q ≤ p) :
    Returns.Chart.gap F.toDensity 0 0 z t ≤ wide N ψ Q := by
  have a := h.2
  rw [reference F h.1,reference F h.1] at a
  rw [Returns.Chart.gap,Force.zero_go,dist_eq_norm]
  exact a.trans (wide_flip n q l ψ)

theorem sliced (n : 0 < N) (q : 0 < Q) (rh : 1 ≤ R) (k : K ⊆ closedBall 0 R) :
    slice F N ψ K Q ⊆ Chart.visitsTwo F.toDensity 0 K (lag F)
      (wide N ψ Q) (wide N ψ Q) (4*R*Q) := by
  rintro z ⟨⟨x,y,p,h⟩,l,u⟩
  have d := distance rh (k x) (k y) u
  refine ⟨x,y,⟨0,F.origin,?_⟩,?_⟩
  · rw [Force.zero_go,F.toDensity.move_self F.origin,F.toDensity.move_self F.origin]
    exact d
  obtain ⟨_,_,t,s,ht,hs,g⟩ := Or.resolve_left h p.not_ge
  exact ⟨s,hs.1,t,ht.1,g,measured hs n q l,measured ht n q l⟩

def bins (N ψ : ℝ) :=
  (Finset.range (⌈Real.logb 2 N⌉₊+1)).filter fun i => dyad (cutoff N ψ) i ≤ 1

theorem bin_spec {i : ℕ} (n : 0 < N) (h : i ∈ bins N ψ) :
    cutoff N ψ ≤ dyad (cutoff N ψ) i ∧ dyad (cutoff N ψ) i ≤ 1 :=
  ⟨le_mul_of_one_le_left (cutoff_pos n ψ).le (one_le_pow₀ (by norm_num)),
    (Finset.mem_filter.mp h).2⟩

theorem bin_count (ψ : ℝ) (e : 0 < η) :
    ∀ᶠ N : ℝ in atTop, ((bins N ψ).card:ℝ) ≤ N^η := by
  filter_upwards [Individual.local_shellCount_eventually e] with N h
  refine le_trans ?_ h.le
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem dyadic_cover (F : FlowData a T) (K : Set PhasePoint) (n : 1 ≤ N) (p : 0 < ψ) :
    forecast F N ψ K ⊆ ⋃ i ∈ bins N ψ, slice F N ψ K (dyad (cutoff N ψ) i) := by
  intro z h
  have np := zero_lt_one.trans_le n
  have c := cutoff_pos np ψ
  obtain ⟨i,l,u⟩ := shell c h.2.2.1.le
  have b := l.trans (min_le_left ..)
  have t : N⁻¹ ≤ cutoff N ψ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le n (by linarith)
  have m : (2:ℝ)^i ≤ N := by
    have g := (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (2:ℝ)^i)).trans b
    rw [← div_eq_mul_inv,div_le_one np] at g
    exact g
  have j : (i:ℝ) ≤ Real.logb 2 N :=
    (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) np).mpr (by simpa using m)
  have a : i ≤ ⌈Real.logb 2 N⌉₊ := by exact_mod_cast j.trans (Nat.le_ceil _)
  exact mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),b⟩,h,l,u⟩

end
end CoulombR12.Initial
