import CoulombR12.AnchorFlight.Paid

/-! Eliminate a common shift and bootstrap the singular interaction using the moment about the pin itself. Extend by free shear only. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval ContDiff
open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open CoulombR3.Section2.Particles Section2.Sync Diagonal Orbit Coordinates PinMoment
open TreeVolume TreeVolume.Kick
open Passages (Profile)
open Passages.Angles (Calibration)
open Anchor
open Restoration (R Rp single edgeX one_cont)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {i j : Fin n} {N M Y Z C H A D L κ ξ ψ ν ρ η μ χ δ σ ε Q W S u s t : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V}

variable (d : Data w B A χ P) (h : Peak cal e F M δ s)
  (b : Paid w cal A Z M χ δ μ n)
  (bd : ‖recorded P e.left e.right s‖ ≤ Z)
  (start : ‖x-recorded P e.left e.right s‖ ≤ R (2*χ) n)
  (same : Anchor.sep x = Anchor.sep (recorded P e.left e.right s))
  (l : light B A χ P e.left e.right) (r : light B A χ P e.right e.left)
  (qp : P.N^(-(1/3:ℝ)) ≤ F.Q)
  (big : P.N^μ ≤ bulkWeight P B.T A e.left e.right)

include d h b bd start same l r qp big in
theorem pair :
    let X := runOnInterval B n (cap cal Z) s x
    let T := recorded P e.left e.right
    let W := rate cal M * R (2*χ) n
    ∀ t ∈ Icc 0 P.t₁, ‖Anchor.sep (X t) - Anchor.sep (T t)‖ ≤ 2*W*|t-s| ∧
      ‖X t - T t‖ ≤ W+R (2*χ) n := by
  intro X T W₀
  have pn := d.actual.ph.positive
  have b₁ := Rp (2*χ) pn
  have a := d.truth e l r
  have k := run_approxOnInterval (init d h b bd start same) h.fit h.date
  let g := x.1.1 - (T s).1.1
  let Y := fun t => slide g (T t)
  have j : ‖g‖ ≤ R (2*χ) n := (norm_fst_le (x.1 - (T s).1)).trans
    ((norm_fst_le (x - T s)).trans start)
  have first : X s = x := begin_atOnInterval (Icc_subset_Icc_right h.fit h.date) _ _ _
  have eq : pos (X s) = pos (Y s) := by rw [first];exact same_slide same
  have vel : ‖speed (X s)-speed (Y s)‖ ≤ R (2*χ) n := by
    rw [first]
    exact (speed_dist x (T s)).trans start
  have wn := mul_nonneg (rate_pos cal h.mp).le b₁.le
  have fee : 0 ≤ error w χ n + B.L0*‖g‖ :=
    add_nonneg (error_nn w χ pn) (mul_nonneg B.hL0 (norm_nonneg _))
  have bound : ∀ t ∈ Icc 0 P.t₁, ‖pos (X t)-pos (Y t)‖ ≤ 0+W₀*|t-s| ∧
      ‖speed (X t)-speed (Y t)‖ ≤ W₀ := by
    refine response_boundsOnInterval (M:=0) k (a.translated g) pn h.date (cost_nn cal h.mp) fee
      (by rw [eq,sub_self,norm_zero])
      (τ:=s) ?_ (.inl ⟨eq,rfl,?_⟩) ?_
    · intro t ht
      change (∫ u in uIcc s t, |u-s| * strengthOnInterval B n (slide g (recorded P e.left e.right u))) ≤ _
      simp_rw [curve_eqOnInterval B e d.actual.ph.size]
      exact h.moment ht
    · have v : 0 ≤ Coordinates.gain (cost cal M) := by
        unfold Coordinates.gain;positivity [cost_nn cal h.mp]
      unfold W₀ rate
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ v
      change ‖speed (X s)-speed (Y s)‖ + _ ≤ _
      linarith only [vel,b.err,mul_le_mul_of_nonneg_left j B.hL0]
    intro t ht
    rw [translate,zero_add]
    exact room d h b bd qp big ht
  intro t ht
  obtain ⟨u,v⟩ := bound _ ht
  rw [zero_add] at u
  have len := durationOnInterval (Icc_subset_Icc_right h.fit h.date) (Icc_subset_Icc_right h.fit ht)
  refine ⟨?_,(norm_sub_le_norm_sub_add_norm_sub _ (Y t) _).trans (add_le_add
    (dist_bound (u.trans (mul_le_of_le_one_right wn len)) v) ((slide_dist _ _).trans j))⟩
  have f := sep_dist (X t) (Y t)
  unfold Y at f
  rw [translate] at f
  linarith only [u,f]

def pairFee (cal : Calibration B.toVlasovBackground) (M : ℝ) := 2*(rate cal M+1)

include d h b bd start same l r qp big in
theorem signed :
    let X := followOnInterval B n (cap cal Z) s x
    (∀ t ∈ Kick.spanOnInterval B, ‖X t‖ ≤ phaseCapOnInterval B (cap cal Z)) ∧
    ∀ t ∈ Icc (-B.Tbar) P.t₁, ‖X t - actualPair P e t‖ ≤ pairFee cal M*R (2*χ) n := by
  refine ⟨fun _ ht => bounded_followOnInterval (init d h b bd start same) (Icc_subset_Icc_right
    h.fit h.date) ht,?_⟩
  intro t ht
  have ht₀ : pin t ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le ht.2 d.actual.ph.nn⟩
  refine (Anchor.freeOnInterval ht h.fit x s _ e).trans ?_
  have c := (pair d h b bd start same l r qp big _ ht₀).2
  unfold pairFee
  linarith only [c]

end
end CoulombR12.AnchorFlight
