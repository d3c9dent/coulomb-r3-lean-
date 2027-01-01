import CoulombR12.ShortRank.Pair

/-! R12 short-cover version of ATG LedgerJoin. All edge integration domains retain their chosen cover interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ShortRank
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles SimpleGraph Section2.Sync
open TreeVolume hiding scale
open scoped Interval ContDiff
open TwoChords TwoChords.CoreGraph Lag FirstEquality
open CoulombR12.CoverCuts (Splits Along)
set_option linter.unusedSectionVars false
variable {B : ExtendedBackground} {L : RoughSpatialField}
variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E : Finset (Sym2 V)}
    {s t a b c p q r d C R K Q : ℝ} {J : Set ℝ} {n k : ℕ}
    {X Y Z : ℝ → PhasePoint} {H : V → ℝ → PhasePoint}
    {P P' : V → PhasePoint} {z₀ : PhasePoint} {α β γ : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω]

variable {M : Model V} {L₁ : Scene B V}

namespace Model

def joint (M : Model V) (L₁ : Scene B V) (G : SimpleGraph V) (S : Finset V)
    (P : V → PhasePoint) (x u v : V) :=
  ∫⁻ z₀, M.mark B G S (L₁.lines (update P x z₀)) s(x,u) *
    M.mark B G S (L₁.lines (update P x z₀)) s(x,v)

def two (M : Model V) := ENNReal.ofReal (kernelFactor (2*M.C))

def rad (M : Model V) (x u v : V) := M.width M.gain s(x,u) s(x,v)
lemma rad_pos (M : Model V) (x u v : V) : 0 < M.rad x u v :=
  M.rp.trans_le (M.width_ge ..)

lemma rad_symm (M : Model V) (x u v : V) : M.rad x v u = M.rad x u v := by
  unfold rad width sharp scale
  split <;> exact congrArg (max M.R) (max_comm _ _)

lemma choose_radius (r : M.ready L₁ G S) (hx : x ∈ S)
    (a : G.Adj x u) (c : G.Adj x v) (n : u ≠ v)
    (l : M.rate s(x,v) ≤ M.rate s(x,u)) :
    ∃ d, Radius M.b M.R (M.p s(x,u)) (M.q s(x,u)) (M.p s(x,v)) (M.q s(x,v))
      d (M.rate s(x,v)) (M.rad x u v) (M.rate s(x,v)) := by
  cases h : M.gain
  · simp only [rad,width,rate,h,Bool.false_eq_true,↓reduceIte]
    exact ⟨_,base_scale M.cut (M.ranges ..) (r.2.1 _ hx _ _ a c n)⟩
  · simp only [rad,width,rate,h,↓reduceIte] at l ⊢
    exact ⟨_,speed_scale M.cut (M.ranges ..) (r.2.2.1 h _ _ c) l⟩

lemma joint_small (r : M.ready L₁ G S) (hx : x ∈ S)
    (a : G.Adj x u) (c : G.Adj x v) (n : u ≠ v)
    (eq : M.tag s(x,u) = M.tag s(x,v))
    (l : M.rate s(x,v) ≤ M.rate s(x,u))
    (mj : MeasurableSet J) (sub : J ⊆ Kick.span B)
    (fits : ∀ z₀, M.sheet L₁ G S P x z₀ ⊆ J) :
    M.joint L₁ G S P x u v ≤ M.two * ENNReal.ofReal (M.rate s(x,v)) *
      peak (M.tag s(x,u) ∩ J) M.b (M.rad x u v) (L₁.lines P u) (L₁.lines P v) := by
  obtain ⟨d,w⟩ := choose_radius r hx a c n l
  unfold joint two
  simp_rw [mark_eq (fits _), ← eq]
  rw [← ENNReal.ofReal_mul (kn (by have := M.cp; positivity))]
  refine ShortTwo.path_bound (J:=M.tag s(x,u) ∩ J) L₁.vol (fun _ a _ b => r.2.2.2.2 s(x,u) _ a.1 _ b.1)
    (M.ranges ..) w M.cp (M.factor_m ..) (M.factor_m ..)
    ((M.measurable _).inter mj) (inter_subset_right.trans sub) ?_ (fun _ _ _ _ _ h k => travel r hx a c h k) M.cut.pos
  intro z₀ t t'
  unfold weightPair
  rw [ENNReal.ofReal_mul (by have := M.pp s(x,u); have := M.qp s(x,u); positivity)]
  exact mul_le_mul' (M.factor_le ..) (M.factor_le ..)

lemma joint_le (r : M.ready L₁ G S) (hx : x ∈ S)
    (a : G.Adj x u) (c : G.Adj x v) (n : u ≠ v)
    (eq : M.tag s(x,u) = M.tag s(x,v))
    (mj : MeasurableSet J) (sub : J ⊆ Kick.span B)
    (fits : ∀ z₀, M.sheet L₁ G S P x z₀ ⊆ J) :
    M.joint L₁ G S P x u v ≤ M.two * ENNReal.ofReal (M.rate s(x,u)) *
      peak (M.tag s(x,u) ∩ J) M.b (M.rad x u v) (L₁.lines P u) (L₁.lines P v) := by
  rcases le_total (M.rate s(x,u)) (M.rate s(x,v)) with i|i
  · have w := joint_small r hx c a n.symm eq.symm i mj sub fits
    rw [rad_symm,peak,BTest_comm,←eq] at w
    have e : M.joint L₁ G S P x u v = M.joint L₁ G S P x v u :=
      lintegral_congr fun _ => mul_comm _ _
    rw [e]
    exact w
  exact (joint_small r hx a c n eq i mj sub fits).trans
    (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal i)) le_rfl)

lemma joint_cap (r : M.ready L₁ G S) (hx : x ∈ S)
    (a : G.Adj x u) (c : G.Adj x v) (n : u ≠ v)
    (eq : M.tag s(x,u) = M.tag s(x,v))
    (keep : ∀ z₀, ∀ t ∈ M.sheet L₁ G S P x z₀,
      M.cap B (L₁.lines P u) (L₁.lines P v) t α) :
    M.joint L₁ G S P x u v ≤ M.two * ENNReal.ofReal (M.rate s(x,u)) * α := by
  refine (joint_le r hx a c n eq (accepted_m B _ _ M.b (M.rad x u v) α)
    inter_subset_left ?_).trans (mul_le_mul' le_rfl (peak_cap (inter_subset_right.trans inter_subset_left)
      (fun _ h => h.2.2)))
  exact fun z₀ t h => ⟨h.1,keep z₀ t h _ _ _⟩

end Model

end
end CoulombR12.ShortRank
