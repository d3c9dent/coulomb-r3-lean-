import CoulombR12.PairKernel.Alignment

/-! The band summation and negative shear of ATG ResidenceShell and ResidencePast, with the speed minimum and the time restriction taken on the same stopped prefix. -/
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

open Residence (Shell band geometric negative_time actual_pos actual_neg)
open TreeVolume (actual)
variable {i j : Fin n}

lemma prefix_positive (endpt : s ≤ P.t₁) (h : Shell P C) (hc : 0 < C) (pn : i ≠ j)
    (pq : 0 < q) (lo : ∀ t ∈ Icc 0 s, q ≤ P.qScale i j t)
    (p : ℝ) (hp : 0 < p) :
    volume {t ∈ Icc 0 s | P.r i j t ≤ p} ≤ ENNReal.ofReal (4*C*p/q) := by
  let u := fun m : ℕ => min 1 (q*2^m)
  let f := fun m => {t ∈ Icc 0 s | u m / 2 < P.qScale i j t ∧ P.qScale i j t ≤ u m ∧
    P.r i j t ≤ p ∧ q*2^m ≤ 2*u m}
  rw [show 4*C*p/q = 2*(2*C*p/q) by ring]
  refine geometric (f:=f) (by positivity) ?_ ?_
  · rintro t ⟨g,v⟩
    obtain ⟨n,a,b,l⟩ := band pq (lo t g) (min_le_left ..)
    exact mem_iUnion.mpr ⟨n,g,a,b,v,l⟩
  intro m
  by_cases w : q*2^m ≤ 2*u m
  · have a : 0 < u m := lt_min one_pos (by positivity)
    refine (measure_mono ?_).trans ((h i j pn _ a (min_le_left ..) p hp).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · exact fun t ht => ⟨⟨ht.1.1,ht.1.2.trans endpt⟩,ht.2.1,ht.2.2.1,ht.2.2.2.1⟩
    rw [inv_pow, ←div_eq_mul_inv,div_div,div_le_div_iff₀ a (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left w (show 0 ≤ C*p by positivity)]
  · have e : f m = ∅ := Set.eq_empty_of_forall_notMem (fun _ l => w l.2.2.2.2)
    rw [e,measure_empty];exact bot_le

lemma prefix_time (endpt : s ≤ P.t₁) (B : ExtendedBackground) (h : Shell P C) (hc : 0 < C) (pn : i ≠ j)
    (pq : 0 < q) (lo : ∀ t ∈ Icc 0 s, q ≤ P.qScale i j t)
    (eq : equivalent P i j) (st : 0 ≤ s) (p : ℝ) (hp : 0 < p) :
    volume {t ∈ Icc (-B.Tbar) s | ‖(actual P i t).1 - (actual P j t).1‖ ≤ p} ≤
      ENNReal.ofReal ((20+4*C)*p/q) := by
  have h₁ := negative_time (P.x i 0-P.x j 0) (P.vRel i j 0) hp pq
    ((lo _ ⟨le_rfl,st⟩).trans eq)
  have h₂ := prefix_positive endpt h hc pn pq lo p hp
  rw [add_mul, add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (measure_mono ?_) ((measure_union_le ..).trans (add_le_add h₁ h₂))
  rintro t ⟨⟨a,b⟩,l⟩
  rcases le_total t 0 with v|v
  · rw [actual_neg P _ _ v] at l
    exact .inl ⟨⟨(neg_le_neg (B.hTbar_le.trans B.hT_le_one)).trans a,v⟩,l⟩
  rw [actual_pos P _ v,actual_pos P _ v] at l
  exact .inr ⟨⟨v,b⟩,l⟩


end
end CoulombR12.TwoDetails
