import CoulombR12.ProbeDetails.Scale

/-! The unconditional estimate applies to any characteristic, independently of the sample, and at prefix length zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ProbeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D γ : ℝ} {i : Fin k} {X V Y U : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]

structure Characteristic (B : VlasovBackground) (s : ℝ) (Y U : ℝ → R3) : Prop where
  yc : ContinuousOn Y (Icc 0 s)
  uc : ContinuousOn U (Icc 0 s)
  position : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s, Y b-Y a = ∫ t in a..b, U t
  velocity : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s, U b-U a = ∫ t in a..b, B.E t (Y t)

theorem acceleration (h : Characteristic B s Y U) (st : s ≤ B.T) :
    ContinuousOn (fun t => B.E t (Y t)) (Icc 0 s) :=
  B.hE_cont.comp (continuousOn_id.prodMk h.yc) (fun _ t => ⟨Icc_subset_Icc_right st t,mem_univ _⟩)

def Single (P : GroupSystem k) (i : Fin k) (n : ℕ) (R s C : ℝ) (Y U : ℝ → R3) :=
  let J := probeSingleDomain (P.x i) (P.v i) Y U R s
  probeRawIntegral (P.x i) Y J 2 ≤ C*probeLog n/R ∧
  probeRawIntegral (P.x i) Y J 3 ≤ C*probeLog n/R^2

def Independent (B : VlasovBackground) (K n : ℕ) (R C : ℝ) :=
  ∀ s ∈ Icc 0 B.T, ∀ {k} (P : GroupSystem k), Probe B n K R s P →
    ∀ i, ∀ Y U : ℝ → R3, Characteristic B s Y U → Single P i n R s C Y U

theorem deterministic (B : VlasovBackground) (K : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ C, D ≤ C → ∀ n, 256 ≤ n → ∀ R, ProbeScaleOK n R →
      Independent B K n R C := by
  obtain ⟨D,dp,d⟩ := probe_single_bounds_det K B.L0 1 B.hL0 zero_le_one
  refine ⟨D,dp,?_⟩
  intro C l n hn R ok s st k P h i Y U e
  obtain ⟨rp,r₁,rlo,four⟩ := scale hn ok
  have ln := (probeLog_pos (by omega : 1 < n)).le
  rcases st.1.eq_or_lt with z|sp
  · subst s
    exact probeSingleBounds_zero (N:=n) (X:=P.x i) (X':=P.v i) (Y:=fun _ => Y)
      (U:=fun _ => U) (dp.le.trans l) rp ln ⟨0,by omega⟩
  obtain ⟨Q,⟨hk,q⟩,x,v⟩ := realize h (by omega) ok st.2 i
  obtain ⟨e₁,e₂,e₃,_,_,e₆,_,e₈,_⟩ := q
  have j : Q.J = Icc 0 s := by rw [GroupSystem.J,Q.ht₀,e₂]
  have u := d hk Q i e₃ e₆ B.E e₈ B.hE_lip_global Y U (by rw [j]; exact e.yc) (by rw [j]; exact e.uc)
    (by rw [j]; exact e.position) (by rw [j]; exact e.velocity)
    (by rw [j]; exact acceleration e st.2)
    R s rp r₁ sp (st.2.trans B.hT_le_one) e₂ (by rw [e₁]; exact rlo) (by rw [e₁]; exact four)
  rw [x,v,e₁] at u
  exact ⟨u.1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right l ln) rp.le),
    u.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right l ln) (sq_nonneg R))⟩

end
end CoulombR12.ProbeDetails
