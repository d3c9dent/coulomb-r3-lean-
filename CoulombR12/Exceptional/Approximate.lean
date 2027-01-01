import CoulombR12.Exceptional.Defect
import CoulombR12.Exceptional.Landing

/-! From the phase defect on one piece to a member of the compact
family used in the weighted exceptional-launch estimate. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

namespace Application
variable {D b : ℝ} {Z : Curve} {Y : ℝ → PhasePoint} {I : Set ℝ} {z : PhasePoint}
    {m n k : ℕ}
attribute [local irreducible] Density.move


lemma back (P : Density T) (ha : a ∈ Icc 0 T) (hz : ‖z‖ ≤ L) :
    ‖P.move a 0 z‖ ≤ domainSize P L := by
  have m := P.m_nonneg
  have n := ha.1.trans ha.2
  have h₀ := left_mem_Icc.mpr n
  have ln := (norm_nonneg _).trans hz
  have u := (norm_snd_le _).trans hz
  have v := P.pos_dist ha ha h₀ u
  rw [P.move_self ha,zero_sub,abs_neg,abs_of_nonneg ha.1,dist_eq_norm] at v
  rw [Prod.norm_def]
  refine max_le ?_ ((P.speed ha h₀ u).trans (domain_speed P n ln).le)
  unfold domainSize
  have c := add_nonneg ln (mul_nonneg m n)
  linarith [norm_sub_norm_le (P.move a 0 z).1 z.1,(norm_fst_le _).trans hz,
    mul_le_mul_of_nonneg_left ha.2 c]

theorem approximate (ht : Icc a b ⊆ Icc 0 T) (ab : a ≤ b) (ha : 0 ≤ A)
    (h : Defect P Y (Icc a b) A) (hz : Z ∈ curves D)
    (y : ∀ t ∈ Icc a b, Z t = (Y t).1)
    (hb : ‖Y a‖ ≤ L) (d : domainSize P L ≤ D)
    (room : A * growth P ≤ D*p^(0.45:ℝ)) :
    Approx P D p (P.move a 0 (Y a),Z) (Icc a b) := by
  have aa := left_mem_Icc.mpr ab
  have a₀ := ht aa
  have o := left_mem_Icc.mpr (a₀.1.trans a₀.2)
  let z := P.move a 0 (Y a)
  have bound (t : ℝ) (tt : t ∈ Icc a b) : ‖Y t-P.move 0 t z‖ ≤ D*p^(0.45:ℝ) := by
    unfold z
    rw [P.move_comp a₀ o (ht tt)]
    exact (compare ht ha h aa tt).trans room
  have sub (t : ℝ) (tt : t ∈ Icc a b) (s : ℝ) (ss : s ∈ Icc a b) :=
    uIcc_subset_Icc ss tt
  refine ⟨⟨mem_closedBall_zero_iff.mpr ((back P a₀ hb).trans d),hz⟩,?_,?_⟩
  · intro t tt
    change dist (Z t) (P.move 0 t z).1 ≤ _
    rw [y t tt,dist_eq_norm]
    exact (norm_fst_le _).trans (bound t tt)
  intro s ss t tt
  change ‖(Z t - (P.move 0 t z).1) - (Z s - (P.move 0 s z).1)‖ ≤ _
  rw [y t tt,y s ss,sub_sub_sub_comm,h.pos s ss t tt,P.pos_step o (ht ss) (ht tt)]
  have i := sub t tt s ss
  rw [←intervalIntegral.integral_sub (h.cont.snd.mono i).intervalIntegrable
    ((P.curve_cont 0 z).snd.intervalIntegrable s t)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    fun r hr => (norm_snd_le (Y r - P.move 0 r z)).trans (bound r (i (uIoc_subset_uIcc hr)))

def agrees (P : Density T) (Z : Curve) (L A : ℝ) (a b : ℝ) :=
  ∃ Y : ℝ → PhasePoint, Defect P Y (Icc a b) A ∧
    (∀ t ∈ Icc a b, Z t = (Y t).1) ∧ ‖Y a‖ ≤ L

theorem join (P : Density T) (hz : Z ∈ curves D)
    (ha : 0 ≤ A) (d : domainSize P L ≤ D)
    (room : A * growth P ≤ D*p^(0.45:ℝ))
    {ι : Type*} [Fintype ι] (hn : Fintype.card ι ≤ n)
    (a b : ι → ℝ)
    (dates : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ T)
    (left : (times T).real (⋃ i, Icc (a i) (b i))ᶜ ≤ D*p^(0.45:ℝ))
    (hs : ∀ i, agrees P Z L A (a i) (b i)) :
    Z ∈ good P D p n := by
  let e := (Fintype.equivFin ι).symm
  choose Y dy xy by₀ using hs
  let F (i : Fin (Fintype.card ι)) : Part :=
    (a (e i),b (e i),P.move (a (e i)) 0 (Y (e i) (a (e i))))
  refine ⟨hz,_,hn,F,?_,fun i => dates (e i),?_⟩
  · have eq : (⋃ i, spanI (F i)) = (⋃ i, Icc (a i) (b i)) :=
      e.surjective.iUnion_comp (fun i => Icc (a i) (b i))
    rwa [omitted,eq]
  · intro i
    obtain ⟨r,s,t⟩ := dates (e i)
    exact approximate (Icc_subset_Icc r t) s ha (dy (e i)) hz (xy (e i)) (by₀ (e i)) d room

end Application

end Exceptional
end
end CoulombR12
