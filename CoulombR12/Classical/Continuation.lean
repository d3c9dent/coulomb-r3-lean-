import CoulombR12.Classical.Existence
import CoulombR12.Classical.Uniqueness
import CoulombR3.Section2.ScaledExtend
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
open CoulombR3.Section2.Background.Picard
namespace CoulombR12.C11
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Box
variable {R L T S : ℝ} {g : ℝ → PhasePoint → ℝ} (P : Density T)

open Scaled (splice across)
theorem left {r : ℝ} (h : r ≤ T) : splice T P.f g r = P.f r := ite_eq_left h
theorem right (e : g 0 = P.f T) {r : ℝ} (h : T ≤ r) : splice T P.f g r = g (r-T) := by
  rcases h.eq_or_lt with rfl|hh
  · simp [splice,e]
  exact ite_eq_right (not_le.mpr hh)

omit [NormedSpace ℝ X] in
theorem splice_cont {A : (PhasePoint → ℝ) → PhasePoint → X}
    (e : g 0 = P.f T)
    (u : ContinuousOn (fun q : ℝ × PhasePoint => A (P.f q.1) q.2) (Icc 0 T ×ˢ univ))
    (v : ContinuousOn (fun q : ℝ × PhasePoint => A (g q.1) q.2) (Icc 0 S ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × PhasePoint => A (splice T P.f g q.1) q.2) (Icc 0 (T+S) ×ˢ univ) := by
  let B := fun q : ℝ × PhasePoint => A (splice T P.f g q.1) q.2
  have hl : ContinuousOn B (Icc 0 T ×ˢ univ) := u.congr fun q h => by
    unfold B; rw [left P h.1.2]
  have hr : ContinuousOn B (Icc T (T+S) ×ˢ univ) := by
    have h : MapsTo (fun q : ℝ × PhasePoint => (q.1-T,q.2)) (Icc T (T+S) ×ˢ univ) (Icc 0 S ×ˢ univ) :=
      fun q hq => ⟨⟨sub_nonneg.mpr hq.1.1,by linarith [hq.1.2]⟩,trivial⟩
    exact (v.comp (by fun_prop) h).congr fun q hq => by
      unfold B; rw [right P e hq.1.1]; rfl
  apply (hl.union_of_isClosed hr (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)).mono
  intro q hq
  rcases le_total q.1 T with h|h
  · exact Or.inl ⟨⟨hq.1.1,h⟩,trivial⟩
  exact Or.inr ⟨⟨h,hq.1.2⟩,trivial⟩


theorem preg : PhaseRegular T P.f := by
  have eq (t) (h : t ∈ Icc 0 T) : fderiv ℝ (P.f t) = P.phaseD t :=
    funext fun x => (P.phaseDeriv t h x).fderiv
  refine ⟨fun t h x => (P.phaseDeriv t h x).differentiableAt,
    P.phaseC.congr (fun q h => (P.phaseDeriv _ h.1 _).fderiv),P.cf,P.hcf.le,?_⟩
  intro t h
  rw [eq _ h]
  exact P.phaseLip _ h

theorem phase_splice (e : g 0 = P.f T) (a : PhaseRegular S g) :
    PhaseRegular (T+S) (splice T P.f g) := by
  have h := preg P
  obtain ⟨B,b,bh⟩ := h.lip
  obtain ⟨C,_,ch⟩ := a.lip
  refine ⟨?_,splice_cont P (A := fun f => fderiv ℝ f) e h.cont a.cont,
    max B C,b.trans (le_max_left ..),?_⟩
  · intro t ht
    rcases le_total t T with k|k
    · rw [left P k]; exact h.diff _ ⟨ht.1,k⟩
    rw [right P e k]; exact a.diff _ ⟨sub_nonneg.mpr k,by linarith [ht.2]⟩
  · intro t ht x y
    rcases le_total t T with k|k
    · rw [left P k]; exact (bh _ ⟨ht.1,k⟩ x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    rw [right P e k]
    exact (ch _ ⟨sub_nonneg.mpr k,by linarith [ht.2]⟩ x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
theorem box_splice (e : g 0 = P.f T) (a : Box R L S g) :
    Box (max P.c₀ R) (max P.cf L) (T+S) (splice T P.f g) := by
  have b : Box P.c₀ P.cf T P.f := by
    have H : Mild (P.f 0) P.c₀ P.cf T P.f := by
      simpa only [show shift P 0 = P.f by funext t; simp [shift] ] using
        shifted P (s := 0) (d := T) le_rfl (by simp) le_rfl le_rfl
    exact H.toBox
  refine ⟨⟨P.hcf.le.trans (le_max_left ..),splice_cont P (A := id) e P.fc a.cont,?_,?_⟩,?_⟩
  · intro t ht z
    rcases le_total t T with k|k
    · rw [left P k]; exact (b.bd _ ⟨ht.1,k⟩ z).trans (le_max_left ..)
    rw [right P e k]; exact (a.bd _ ⟨sub_nonneg.mpr k,by linarith [ht.2]⟩ z).trans (le_max_right ..)
  · intro t ht z
    rcases le_total t T with k|k
    · rw [left P k]; exact fun hz => (b.supp _ ⟨ht.1,k⟩ z hz).trans (le_max_left ..)
    rw [right P e k]; exact fun hz => (a.supp _ ⟨sub_nonneg.mpr k,by linarith [ht.2]⟩ z hz).trans (le_max_right ..)
  · intro t ht x y
    rcases le_total t T with k|k
    · rw [left P k]
      exact (b.lip _ ⟨ht.1,k⟩ x y).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    rw [right P e k]
    exact (a.lip _ ⟨sub_nonneg.mpr k,by linarith [ht.2]⟩ x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
theorem glue (P : Density T) (ht : 0 ≤ T) (hs : 0 < S)
    (h : Mild (P.f T) R L S g) (a : PhaseRegular S g) :
    ∃ Q : Density (T+S), ∀ t ∈ Icc 0 T, Q.f t = P.f t := by
  have e := h.initial hs.le
  let F := splice T P.f g
  let B := box_splice P e h.toBox
  have H : Mild (P.f 0) (max P.c₀ R) (max P.cf L) (T+S) F := by
    refine ⟨B,?_⟩
    intro t h' z
    let u := (B.flow h').atPhase z
    let m (r : ℝ) := F r (u r)
    have hu : ContinuousOn u (Icc 0 t) := ((B.flow h').continuousOn z).mono (Icc_subset_Icc_right h'.2)
    have hm : ContinuousOn m (Icc 0 t) :=
      B.cont.comp (continuousOn_id.prodMk hu) (fun r hr => ⟨Icc_subset_Icc_right h'.2 hr,trivial⟩)
    have hd (r) (hr : r ∈ Ioo 0 t) (ne : r ≠ T) : HasDerivAt m 0 r := by
      have hv : HasDerivAt u (vector F r (u r)) r :=
        path_deriv B h' z ⟨hr.1,hr.2.trans_le h'.2⟩
      rcases lt_or_gt_of_ne ne with l|l
      · have hf : F r = P.f r := left P l.le
        have eq : vector F r = vector P.f r := by
          funext y; unfold vector selfField; rw [hf]
        rw [eq] at hv
        have hv' := (P.derivative r ⟨hr.1,l⟩ (u r)).comp_hasDerivAt r
          ((hasDerivAt_id' r).prodMk hv)
        change HasDerivAt (fun s => P.f s (u s))
          (P.df r (u r) (1,(u r).2,selfField P.f r (u r).1)) r at hv'
        rw [P.vlasov r ⟨hr.1,l⟩] at hv'
        apply hv'.congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds l] with s hsr
        exact congrFun (left P (g := g) (le_of_lt hsr)) _
      · have hf : F r = g (r-T) := right P e l.le
        have eq : vector F r = vector g (r-T) := by
          funext y; unfold vector selfField; rw [hf]
        rw [eq] at hv
        have hrt : r-T ∈ Ioo 0 S := ⟨sub_pos.mpr l,by linarith [hr.2,h'.2]⟩
        have hg := h.total hrt (d := fun t => fderiv ℝ (g t))
          (fun t hq x => (a.diff t hq x).hasFDerivAt) a.cont (u r)
        have hv' := hg.comp_hasDerivAt r (((hasDerivAt_id' r).sub_const T).prodMk hv)
        have hz : transverse (vector g (r-T) (u r)) (1,vector g (r-T) (u r)) = 0 := by
          simp [transverse]
        simp only [ContinuousLinearMap.comp_apply,hz,map_zero] at hv'
        apply hv'.congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds l] with s hsr
        exact congrFun (right P e (le_of_lt hsr)) _
    have eq := across h'.1 ht hm hd
    have hz : u t = z := (B.flow h').initial h' z
    unfold m at eq
    rw [hz,show F 0 = P.f 0 from left P ht] at eq
    rw [Picard.update,B.back_eq h']
    exact eq
  obtain ⟨Q,hQ⟩ := of_mild H (by positivity) (P.nonneg 0 ⟨le_rfl,ht⟩) P.prob (phase_splice P e a)
  exact ⟨Q,fun t hq => by rw [hQ]; exact left P hq.2⟩
variable {p : PhasePoint → ℝ}

theorem at_time (P : Density T) {t : ℝ} (ht : t ∈ Icc 0 T) : Regular (P.f t) := by
  obtain ⟨B,hb,v⟩ := (preg P).lip
  exact ⟨(preg P).diff _ ht,B,hb,v _ ht⟩

theorem uniform_classical_restart (hp : HasCompactSupport p) (hc : Regular p)
    (S A U : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {T : ℝ} (P : Density T), 0 ≤ T → T ≤ U →
      P.f 0 = p → (∀ z, P.f T z ≠ 0 → ‖z‖ ≤ S) →
      (∫ t in (0:ℝ)..T, P.D₀ t) ≤ A →
      ∃ Q : Density (T+δ), ∀ t ∈ Icc 0 T, Q.f t = P.f t := by
  obtain ⟨R,L,_,_,hr⟩ := uniform_restart hp hc.c1 S A U
  refine ⟨radius R L,positive R L,?_⟩
  intro T P ht hu h0 hs hi
  obtain ⟨a,_⟩ := hr P ht hu h0 hs hi
  have hd := positive R L
  obtain ⟨g,H,hg⟩ := solve a (at_time P ⟨ht,le_rfl⟩) hd.le le_rfl
  exact glue P ht hd H hg

/-- Every classical prefix of the same initial datum agrees with the
extension, by uniqueness on the overlap. The bounds need only hold along
a cofinal sequence of prefixes. -/
theorem continuation (hp : HasCompactSupport p) (hc : Regular p) {U S A : ℝ}
    (prefixes : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ T < U ∧ U-ε < T ∧
      ∃ P : Density T, P.f 0 = p ∧
        (∀ z, P.f T z ≠ 0 → ‖z‖ ≤ S) ∧ (∫ t in (0:ℝ)..T, P.D₀ t) ≤ A) :
    ∃ V : ℝ, U < V ∧ ∃ Q : Density V, Q.f 0 = p ∧
      ∀ {T : ℝ} (P : Density T), T ≤ U → P.f 0 = p →
        ∀ t ∈ Icc 0 T, Q.f t = P.f t := by
  obtain ⟨δ,hd,h⟩ := uniform_classical_restart hp hc S A U
  obtain ⟨T,ht,hu,hnear,P,h0,hs,hi⟩ := prefixes δ hd
  obtain ⟨Q,hQ⟩ := h P ht hu.le h0 hs hi
  have e := (hQ 0 ⟨le_rfl,ht⟩).trans h0
  refine ⟨T+δ,by linarith,Q,e,?_⟩
  intro t F htu hF r hr
  exact overlap Q F (e.trans hF.symm) r ⟨hr.1,le_min (by linarith [hr.2]) hr.2⟩
end
end CoulombR12.C11
