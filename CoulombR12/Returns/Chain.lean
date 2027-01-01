import CoulombR12.Returns.Separation

/-! The short-lag estimate for ATG phase chains. The forcing may be
any integrable function common to the two copies. Both phases receive
the same translations at the joins. No field budget is imposed. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Local

private abbrev Position := ContinuousLinearMap.fst ℝ R3 R3
private abbrev Velocity := ContinuousLinearMap.snd ℝ R3 R3

private theorem rough_short_components {a b : ℝ} {P : ℝ → PhasePoint} {A : ℝ → R3}
    (hp : ContinuousOn P (uIcc a b)) (ha : IntegrableOn A (uIcc a b))
    (he : ∀ t ∈ uIcc a b, P t - P a = ∫ r in a..t, ((P r).2, A r)) :
    ∀ t ∈ uIcc a b, (P t).1 - (P a).1 = ∫ r in a..t, (P r).2 ∧
      (P t).2 - (P a).2 = ∫ r in a..t, A r := by
  intro t ht
  have hI : IntegrableOn (fun r => ((P r).2, A r)) (uIcc a b) :=
    (continuous_snd.comp_continuousOn hp).integrableOn_uIcc.prodMk ha
  have hi := hI.mono_set (uIcc_subset_uIcc_left ht)
  constructor
  · have h := congrArg Position (he t ht)
    rw [← Position.intervalIntegral_comp_comm hi.intervalIntegrable] at h
    exact h
  · have h := congrArg Velocity (he t ht)
    rw [← Velocity.intervalIntegral_comp_comm hi.intervalIntegrable] at h
    exact h

private noncomputable def roughPiece {E : Type*} (s m : ℝ) (P Q : ℝ → E) : ℝ → E :=
  by
  classical
  exact fun r => if r ∈ uIcc s m then P r else Q r

/-- Join two integral equations at a time between the launch and the
observation. The state agrees at the join. The right-hand side can
jump there since a single time carries zero Lebesgue measure. -/
private theorem rough_join_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {s m t : ℝ} (hm : m ∈ uIcc s t) (P Q F G : ℝ → E)
    (hasP : ContinuousOn P (uIcc s m)) (hasQ : ContinuousOn Q (uIcc m t))
    (hf : IntegrableOn F (uIcc s m)) (hg : IntegrableOn G (uIcc m t))
    (hj : P m = Q m)
    (he₁ : ∀ r ∈ uIcc s m, P r - P s = ∫ u in s..r, F u)
    (he₂ : ∀ r ∈ uIcc m t, Q r - Q m = ∫ u in m..r, G u) :
    let S := roughPiece s m P Q
    let f := roughPiece s m F G
    ContinuousOn S (uIcc s t) ∧ IntegrableOn f (uIcc s t) ∧
    (∀ r ∈ uIcc s t, S r - S s = ∫ u in s..r, f u) ∧
    S s = P s ∧ S t = Q t := by
  classical
  intro S f
  have hleft (r : ℝ) (hr : r ∈ uIcc s m) : S r = P r := by simp [S,roughPiece,hr]
  have hlF (r : ℝ) (hr : r ∈ uIcc s m) : f r = F r := by simp [f,roughPiece,hr]
  have hinter (r : ℝ) (hr : r ∈ uIcc m t) (hr' : r ∈ uIcc s m) : r = m := by
    rcases mem_uIcc.mp hm with h | h
    · rw [uIcc_of_le h.1] at hr'
      rw [uIcc_of_le h.2] at hr
      exact le_antisymm hr'.2 hr.1
    · rw [uIcc_of_ge h.2] at hr'
      rw [uIcc_of_ge h.1] at hr
      exact le_antisymm hr.2 hr'.1
  have hright (r : ℝ) (hr : r ∈ uIcc m t) : S r = Q r := by
    by_cases h : r ∈ uIcc s m
    · rw [hinter r hr h, hleft _ right_mem_uIcc, hj]
    · simp [S,roughPiece,h]
  have hrG (r : ℝ) (hr : r ∈ uIcc m t) (hn : r ≠ m) : f r = G r :=
    by simp [f,roughPiece,show r ∉ uIcc s m from fun hr' => hn (hinter r hr hr')]
  have hc : ContinuousOn S (uIcc s t) :=
    ((hasP.congr hleft).union_of_isClosed (hasQ.congr hright) isClosed_uIcc isClosed_uIcc).mono
      uIcc_subset_uIcc_union_uIcc
  have hf' : IntegrableOn f (uIcc s m) := hf.congr_fun (fun r hr => (hlF r hr).symm) measurableSet_uIcc
  have hg' : IntegrableOn f (uIcc m t) := by
    apply hg.congr
    filter_upwards [ae_restrict_mem measurableSet_uIcc,
      (Measure.ae_ne volume m).filter_mono MeasureTheory.ae_restrict_le] with r hr hn
    exact (hrG r hr hn).symm
  refine ⟨hc,(hf'.union hg').mono_set uIcc_subset_uIcc_union_uIcc,?_,
    hleft _ left_mem_uIcc,hright _ right_mem_uIcc⟩
  intro r hr
  rw [hleft _ left_mem_uIcc]
  by_cases hl : r ∈ uIcc s m
  · rw [hleft _ hl, he₁ r hl]
    exact intervalIntegral.integral_congr (fun u hu => (hlF u (uIcc_subset_uIcc_left hl hu)).symm)
  · have hR : r ∈ uIcc m t := (uIcc_subset_uIcc_union_uIcc hr).resolve_left hl
    have he : (∫ u in m..r, f u) = ∫ u in m..r, G u := by
      apply intervalIntegral.integral_congr_uIoo
      intro u hu
      exact hrG u (uIcc_subset_uIcc_left hR (uIoo_subset_uIcc_self hu))
        (fun hh => by subst u; exact left_notMem_uIoo hu)
    rw [hright _ hR, ← intervalIntegral.integral_add_adjacent_intervals hf'.intervalIntegrable
      ((hg'.mono_set (uIcc_subset_uIcc_left hR)).intervalIntegrable),
      intervalIntegral.integral_congr (fun u hu => hlF u hu), ← he₁ m right_mem_uIcc,
      he, ← he₂ r hR, hj]
    abel

variable {B : RoughSpatialField} {a b s t l H r : ℝ} {F : PhasePoint → PhasePoint}

/-- An upper bound for the spatial Lipschitz constant on the relevant interval. -/
def Bound (B : RoughSpatialField) (a b H : ℝ) :=
  ∀ t ∈ Icc a b, ∀ x y, ‖B.value t x - B.value t y‖ ≤ H * ‖x - y‖

private theorem glue (hbnd : Bound B a b H) (h : PhaseChain B a b true s t l F)
    (x y : PhasePoint) :
    s ∈ Icc a b ∧ t ∈ Icc a b ∧
    ∃ (P : ℝ → PhasePoint) (A : ℝ → R3), ContinuousOn P (uIcc s t) ∧
      IntegrableOn A (uIcc s t) ∧ P s = x-y ∧ P t = F x-F y ∧
      (∀ r ∈ uIcc s t, P r - P s = ∫ z in s..r, ((P z).2,A z)) ∧
      ∀ r ∈ uIcc s t, ‖A r‖ ≤ H * ‖(P r).1‖ := by
  induction h generalizing x y with
  | @leg s t hs ht g hg =>
    obtain ⟨hc,hi,he⟩ := B.short_difference hs hg x y
    have sub := uIcc_subset_Icc hs ht
    refine ⟨hs,ht,_,_,hc.mono sub,hi.mono_set sub,?_,rfl,
      fun r hr => he s hs r (sub hr),fun r hr => hbnd r (sub hr) _ _⟩
    simp [(B.flow hs hg).initial hs]
  | @join s m t l r F G _ _ v mono ih jh =>
    obtain ⟨hs,_,P,A,hp,ha,ps,pm,pe,pb⟩ := ih x y
    obtain ⟨_,ht,Q,D,hq,hd,qm,qt,qe,qb⟩ := jh (F x + v) (F y + v)
    rw [add_sub_add_right_eq_sub] at qm
    let L := fun z => ((P z).2,A z)
    let R := fun z => ((Q z).2,D z)
    have il : IntegrableOn L (uIcc s m) :=
      (continuous_snd.comp_continuousOn hp).integrableOn_uIcc.prodMk ha
    have ir : IntegrableOn R (uIcc m t) :=
      (continuous_snd.comp_continuousOn hq).integrableOn_uIcc.prodMk hd
    obtain ⟨hc,hi,he,h1,h2⟩ := rough_join_integral (mono rfl) P Q L R hp hq il ir
      (pm.trans qm.symm) pe qe
    let U := roughPiece s m P Q
    let W := roughPiece s m A D
    have eq : roughPiece s m L R = fun z => ((U z).2,W z) := by
      funext z
      by_cases hz : z ∈ uIcc s m <;> simp [roughPiece,U,W,L,R,hz]
    rw [eq] at hi he
    refine ⟨hs,ht,U,W,hc,hi.snd,h1.trans ps,h2.trans qt,he,?_⟩
    intro z hz
    by_cases h : z ∈ uIcc s m
    · simpa [U,W,roughPiece,h] using pb z h
    have h' : z ∈ uIcc m t := by
      simp only [mem_uIcc] at h hz ⊢
      grind
    simpa [U,W,roughPiece,h] using qb z h'

/-- Monotone phase chains of arbitrary finite length. -/
theorem chain_separates (hbnd : Bound B a b H) (h : PhaseChain B a b true s t l F)
    (hp : 0 ≤ H) (hr : 0 ≤ r) (small : (1+r) * (H*|t-s|^2) ≤ r) (x u v : R3) :
    (1-r) * |t-s| * ‖u-v‖ ≤ ‖(F (x,u)).1 - (F (x,v)).1‖ := by
  obtain ⟨_,_,P,A,hc,hi,h0,h1,he,hb⟩ := glue hbnd h (x,u) (x,v)
  have hin : P s = (0,u-v) := h0.trans (by simp)
  have he' := rough_short_components hc hi he
  have p (z) (hz : z ∈ uIcc s t) : (P z).1 = ∫ r in s..z, (P r).2 := by
    simpa only [hin,sub_zero] using (he' z hz).1
  have q (z) (hz : z ∈ uIcc s t) : (P z).2 - (u-v) = ∫ r in s..z, A r := by
    simpa only [hin] using (he' z hz).2
  have j := separation hp hr small (continuous_fst.comp_continuousOn hc)
    (continuous_snd.comp_continuousOn hc) p q
    ((ae_restrict_mem measurableSet_uIcc).mono (fun z hz => hb z hz))
  rw [Function.comp_apply,h1] at j
  exact j

def localTime (H : ℝ) := 1 / (4 * Real.sqrt (H+1))
theorem localTime_pos (h : 0 ≤ H) : 0 < localTime H := by unfold localTime; positivity

theorem localTime_le (h : 0 ≤ H) (e : |t-s| ≤ localTime H) :
    H*|t-s|^2 ≤ 1/16 := by
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) e 2) h)
  unfold localTime
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  linarith

/-- The same constant 14/15 as in the earlier global short-time proof,
now valid on any sufficiently short leg even at a late launch. -/
theorem local_expansion (h : PhaseChain B a b true s t l F)
    (e : |t-s| ≤ localTime B.lip) (x u v : R3) :
    (14/15:ℝ) * |t-s| * ‖u-v‖ ≤ ‖(F (x,u)).1 - (F (x,v)).1‖ := by
  have q := localTime_le B.lip_nonneg e
  rw [show (14/15:ℝ)=1-1/15 by norm_num]
  exact chain_separates (fun r _ => B.value_lipschitz r) h B.lip_nonneg
    (by norm_num) (by linarith) x u v

theorem flow_expansion (B : RoughSpatialField) {g : ℝ → R3} (hg : IntegrableOn g (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (e : |t-s| ≤ localTime B.lip) (x u v : R3) :
    (14/15:ℝ) * |t-s| * ‖u-v‖ ≤
      ‖((B.flow hs hg).atPhase (x,u) t).1 - ((B.flow hs hg).atPhase (x,v) t).1‖ :=
  local_expansion (B:=B) (.leg hs ht hg) e x u v

end Local
end
end CoulombR12
