import CoulombR12.Passages.Bulk
import CoulombR12.Passages.Individual

/-! Physical prefix statement with the exact maximum Q and separate primitive norms. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Encounters
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background Passages Passages.Individual
open scoped RealInnerProductSpace Interval
variable {N : ℕ} {P : GroupSystem N} {i j : Fin N} {T s a b ε c D M : ℝ}
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

def Qmax (P : GroupSystem N) (i j : Fin N) :=
  sSup (P.qScale i j '' Icc 0 P.t₁)

theorem attained (F : Profile P i j) :
    ∃ t ∈ Icc 0 P.t₁, P.qScale i j t = Qmax P i j ∧
    ∀ u ∈ Icc 0 P.t₁, P.qScale i j u ≤ Qmax P i j := by
  have e : ContinuousOn (P.qScale i j) (Icc 0 P.t₁) := by
    rw [←F.h0]
    exact P.qScale_continuousOn F.hsim
  have k := isCompact_Icc.image_of_continuousOn e
  obtain ⟨t,h,d⟩ := k.sSup_mem ((nonempty_Icc.mpr F.law.time).image _)
  exact ⟨t,h,d,fun _ hu => le_csSup k.bddAbove (mem_image_of_mem _ hu)⟩

theorem radial (F : Profile P i j) (ha : a ∈ Icc 0 P.t₁) (hb : b ∈ Icc 0 P.t₁)
    (hab : a ≤ b) (small : b-a ≤ 4*F.lag) :
    Qmax P i j * (b-a) ≤ (F.Cq/F.c) * (P.r i j a + P.r i j b) := by
  obtain ⟨t,ht,l,_⟩ := attained F
  have u : Qmax P i j ≤ F.Cq * F.Q := l.symm.trans_le (F.hq t ht).2
  have cn := F.hc
  have d : F.c * (F.Q * (b-a)) ≤ P.r i j a + P.r i j b := by
    have e := abs_of_nonneg (sub_nonneg.mpr hab)
    rcases le_total (P.r i j a) (P.r i j b) with h|h
    · have w := F.wide a ha b hb (e.trans_le small) h
      rw [e] at w
      linarith only [w,mul_pos cn (F.hsep a ha),F.hsep a ha]
    have g := (abs_sub_comm a b).trans e
    have w := F.wide b hb a ha (g.trans_le small) h
    rw [g] at w
    linarith only [w,mul_pos cn (F.hsep b hb),F.hsep b hb]
  refine (mul_le_mul_of_nonneg_right u (sub_nonneg.mpr hab)).trans ?_
  have v := mul_le_mul_of_nonneg_left d (zero_le_one.trans F.hCq)
  rw [div_mul_eq_mul_div,le_div_iff₀ cn]
  exact (le_of_eq (by ring)).trans v

/-- Lemma pass:short. The two individual remainders may reach their maxima at
different dates. Constants are fixed before choosing the sample or the pair. -/
theorem pass_short (B : VlasovBackground) (β : ℝ) :
    0 < cell B.T B.L0 ∧ 4*cell B.T B.L0 < B.T ∧
    ∃ ε C H : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 < H ∧
      ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample B N Ω} {w : Ω} {s : ℝ} {P : GroupSystem N},
        IsPhysicalSystem B S w s P → ∀ {G : SimpleGraph (Fin N)},
        (∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
          FormsBulkTestGroupOn B P s (bulkKStar β) U) →
        ∀ e : LocalEdge P, ∀ δ ≤ ε, Isolated B e δ →
          (∀ t ∈ Icc 0 P.t₁, e.initialScale / C ≤ P.qScale e.left e.right t ∧
            P.qScale e.left e.right t ≤ Qmax P e.left e.right) ∧
          Qmax P e.left e.right ≤ C * e.initialScale ∧
          ∀ a ∈ Icc 0 P.t₁, ∀ b ∈ Icc 0 P.t₁, a ≤ b → b-a ≤ 4*cell B.T B.L0 →
            Qmax P e.left e.right * (b-a) ≤ H * (P.r e.left e.right a + P.r e.left e.right b) := by
  obtain ⟨p,h,_⟩ := cell_spec B.hT B.hL0
  obtain ⟨u,c,_,C,_,_,up,cp,_,cq,_,_,f⟩ := localProfiles_of_bulk B β
  refine ⟨p,h,u,C,C/c,up,cq,div_pos (zero_lt_one.trans_le cq) cp,?_⟩
  intro N Ω _ S w s P g G groups e δ l y
  have k : Isolated B e u := y.trans (mul_le_mul_of_nonneg_right l
    (P.qScale_pos_of_r_pos (P.hsep _ _ e.property.2.1 e.property.2.2 0
     (by rw [g.2.2.1]; exact left_mem_Icc.mpr (g.1.trans_eq g.2.2.2.1.symm)))).le)
  obtain ⟨F,q,v,_,d,_,m,_⟩ := f g groups e (Individual.relative g k)
  obtain ⟨t,ht,z,b⟩ := attained F
  rw [←d,←v,←q,←m]
  exact ⟨fun a ha => ⟨(F.hq a ha).1,b a ha⟩,z.symm.trans_le (F.hq t ht).2,
    fun _ ha _ hb l s => radial F ha hb l s⟩

end
end CoulombR12.Encounters
