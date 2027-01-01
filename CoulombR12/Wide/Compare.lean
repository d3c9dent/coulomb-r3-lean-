import CoulombR12.Wide.Domain

/-! Two actual hits inside the time-thickened set give the planar Taylor inequality. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Wide
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
open Exceptional Returns
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
open Rectangular
variable {X B : R3 →L[ℝ] R3} {j g u : R3} {f : R3 →L[ℝ] ℝ}
  {D : ℝ} {l : Launch} {Y : Piece} {I J : Set ℝ} {e : Site}

open Exceptional.Rank (start kick drift drift_nn date_change shifted shifted_norm remainder)
variable {z' : PhasePoint} {w' : R3} {i k : Axis}

lemma sum_identity (a b : ℝ) (x y h : R3) :
    ‖a • (x-y)+h‖ = ‖(a-b) • (x-y)+(b • x-b • y+h)‖ := by
  rw [sub_smul,←smul_sub]
  congr 1
  abel

lemma witness_difference {τ τ' : ℝ} (d : |τ'-τ| ≤ L)
    (m : |τ-s| ≤ p) (n : |τ'-t| ≤ p) :
    |(τ'-τ)-(t-s)| ≤ 2*p ∧ |t-s| ≤ L+2*p := by
  obtain ⟨x,y⟩ := abs_le.mp d
  obtain ⟨a,b⟩ := abs_le.mp m
  obtain ⟨c,e⟩ := abs_le.mp n
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [x,y,a,b,c,e]

theorem compare (dn : 0 ≤ D) (pp : 0 < p) (pu : p ≤ 1)
    (hy : Approx P D p Y I) (hs : s ∈ Icc 0 T ∩ I) (ht : t ∈ Icc 0 T ∩ I)
    (g : seen P Y R p (site P z a) (shifted P z a w) s)
    (g' : seen P Y R p (site P z b) (shifted P z b w') t)
    {τ τ' : ℝ} (m : |τ-s| ≤ p) (n : |τ'-t| ≤ p)
    {A B : ℝ} (l : ‖(((b,w'),τ')-((a,w),τ) : Space)‖ ≤ A+B) :
    ‖effect P z a w Y s (((b,w'),τ')-((a,w),τ))‖ ≤ remainder (price P R D) p A B := by
  have tn := hs.1.1.trans hs.1.2
  have rn := (norm_nonneg _).trans g.2.1
  have ln := (norm_nonneg _).trans l
  have wp : ‖w'‖ ≤ 2*R+1 :=
    (shifted_norm (P.move 0 b z).2 w' g'.2.1 g'.2.2.1).trans (by linarith)
  have wu : ‖w‖ ≤ 2*R+1 :=
    (shifted_norm (P.move 0 a z).2 w g.2.1 g.2.2.1).trans (by linarith)
  have da : |a-b| ≤ A+B := by
    rw [abs_sub_comm,←Real.norm_eq_abs]
    exact (norm_fst_le _).trans ((norm_fst_le _).trans l)
  have dv : ‖w'-w‖ ≤ A+B := (norm_snd_le _).trans ((norm_fst_le _).trans l)
  have dt : |τ'-τ| ≤ A+B := (norm_snd_le _).trans l
  have par : ‖(((a-b) • w,w'-w) : PhasePoint)‖ ≤ (2*R+1)*(A+B) := by
    rw [Prod.norm_def,norm_smul,Real.norm_eq_abs,mul_comm]
    exact max_le (mul_le_mul wu da (abs_nonneg _) (by positivity))
      (dv.trans (le_mul_of_one_le_left ln (by linarith)))
  have hb := joint P (a:=a) (b:=b) g.1 g'.1 z wp da dv
  have u := mix P (a:=a) (b:=b) g.1 g'.1 hs.1 ht.1 (by positivity) ln par hb
  have v := pos_time_taylor P (left_mem_Icc.mpr tn) hs.1 ht.1 Y.1
  have j : dist (P.move a s (start P z a w)).1 (Y.2 s) ≤ p := g.2.2.2
  have j' : dist (P.move b t (start P z b w')).1 (Y.2 t) ≤ p := g'.2.2.2
  rw [dist_eq_norm] at j j'
  have r := hy.error s hs.2 t ht.2
  unfold Exceptional.residual at r
  have f := (Rank.cancel (x:=(P.move b t (start P z b w')).1)
    (x':=(P.move a s (start P z a w)).1) (v:=(t-s) • (P.move a s (start P z a w)).2)
    (v':=(t-s) • (P.move 0 s Y.1).2) (z:=Y.2 t) (z':=Y.2 s)
    (h:=(P.move 0 t Y.1).1) (h':=(P.move 0 s Y.1).1)
    (y:=dPos P a s (start P z a w) ((a-b) • w,w'-w))).trans (add_le_add (add_le_add (add_le_add j' j) r) (add_le_add u v))
  let J := jump P (site P z a).1 (shifted P z a w) Y.1 s
  have fj : ‖J‖ ≤ Rank.factor P R D := col_bound g hs.1 hy.bounds none
  obtain ⟨i,o⟩ := witness_difference dt m n
  have a₀ : ‖((τ'-τ)-(t-s)) • J‖ ≤ 2*p*Rank.factor P R D := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul i fj (norm_nonneg _) (by positivity)
  have e := (norm_add_le ..).trans (add_le_add a₀ f)
  refine le_trans (le_of_eq ?_) (e.trans (amt_le (cost_nn P tn (by positivity))
    P.m_nonneg dn (Rank.factor_nn P rn D) pp pu ln (abs_nonneg _) o))
  unfold effect
  simp only [Prod.fst_sub,Prod.snd_sub,show (b-a) • (-w) = (a-b) • w by
    rw [smul_neg,←neg_smul,neg_sub] ]
  exact sum_identity (τ'-τ) (t-s) (P.move a s (start P z a w)).2
    (P.move 0 s Y.1).2 (dPos P a s (start P z a w) ((a-b) • w,w'-w))

end
end CoulombR12.Wide
