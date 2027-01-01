import CoulombR12.RecordCover.Choose
import CoulombR12.RecordCover.Growth

/-! Choose the accuracy and exponential constants once for all class functions, labels, starting horizons and resolutions. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.RecordCover
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}
open PolyDetails
variable {i : Fin k} {g : ℝ}
open LeafDetails
variable {B : VlasovBackground} {N : ℝ} {f : Fin k → ℕ}
variable {α : Type u} {U : Type} {V : Type} {P₀ P₁ : α → Prop} {r : α → U} {w : α → V}
open TreeRecords
variable {M : TestGroup k → Prop} {T T' : DyadicTree}
open TraversalDetails
variable {J : ℕ}

theorem fixed_constant (K : ℕ) (f : ℕ → ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ k ≤ K, f k ≤ A := by
  obtain ⟨a,h⟩ := ((Set.finite_Iic K).image f).bddAbove
  exact ⟨max 1 a,lt_max_of_lt_left zero_lt_one,
    fun k hk => (h (mem_image_of_mem f (show k ∈ Set.Iic K from hk))).trans (le_max_right ..)⟩

theorem Tracks.mono {A A' R R' : ℝ} (h : Tracks B k n s b δ A R)
    (bp : 0 ≤ b) (dp : 0 ≤ δ) (acc : A ≤ A') (price : R ≤ R') :
    Tracks B k n s b δ A' R' := by
  obtain ⟨m,u,r,h,w,y⟩ := h
  refine ⟨m,u,r,h.trans price,w,fun a f X x => ?_⟩
  obtain ⟨i,p,q,g,z⟩ := y a f X x
  exact ⟨i,p,q,fun j t ht => (g j t ht).trans (by gcongr),
    fun j t ht => (z j t ht).trans (by gcongr)⟩

theorem by_size (B : VlasovBackground) (K : ℕ) :
    ∃ A R : ℝ, 0 < A ∧ 0 < R ∧
    ∀ (n : ℕ), 3 ≤ n → ∀ s b δ : ℝ, 0 ≤ s → (n:ℝ)⁻¹ ≤ b → (n:ℝ)⁻¹ ≤ δ → δ ≤ 1 →
    ∀ k, 0 < k → k ≤ K →
      Tracks B k n s b δ A (Real.exp (R*(Real.log n+δ⁻¹))) := by
  have ep := zero_lt_one.trans_le B.hC0
  obtain ⟨C,D,cp,dp,trees⟩ := PolyDetails.partition K B.L0 1 B.C0 B.Emax B.hL0
    zero_le_one ep B.hEmax
  obtain ⟨A,ap,acc⟩ := fixed_constant K (fun k => stability k C B.L0)
  obtain ⟨R,rp,price⟩ := fixed_constant K (fun k => rate k B.C0 C D B.L0)
  refine ⟨A,R,ap,rp,?_⟩
  intro n hn s b δ sn nb nd du k hk hK
  have n3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have np : (1:ℝ) ≤ n := by linarith
  have pn := zero_lt_one.trans_le np
  have dn := (inv_pos.mpr pn).trans_le nd
  have lp := ((Real.lt_log_iff_exp_lt pn).mpr (Real.exp_one_lt_three.trans_le n3)).le
  let z := Real.log n + δ⁻¹
  have lz : Real.log n ≤ z := le_add_of_nonneg_right (by positivity)
  have one := lp.trans lz
  let J := ⌈D*z⌉₊
  have cap : (J:ℝ) ≤ (D+1)*z := by
    have zp := zero_lt_one.trans_le one
    have bnd := Nat.ceil_lt_add_one (mul_pos dp zp).le
    unfold J
    linarith
  refine Tracks.mono (realized B hk np nb sn (zero_le_one.trans cp) du J ?_)
    ((inv_pos.mpr pn).le.trans nb) dn.le (acc k hK)
    ((growth ep.le pn lz one cap).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (price k hK) (zero_le_one.trans one))))
  rintro f X ⟨nx,tx,l,a,e,g,_⟩
  have low : X.N⁻¹ ≤ δ := nx.symm ▸ nd
  obtain ⟨v,_,p,_⟩ := trees k hK X l g a e δ low
  obtain ⟨T,t,r⟩ := exists_tree low v
  rw [tx,nx] at t
  refine ⟨T,t,r.trans (Nat.cast_le (α:=ℝ) |>.mp ?_)⟩
  rw [nx] at p
  exact p.trans (Nat.le_ceil _)

end
end CoulombR12.RecordCover
