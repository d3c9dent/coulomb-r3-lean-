import CoulombR12.SingularTimes.Dominance
import CoulombR12.SingularTimes.Cover
import CoulombR12.SingularTimes.Gram

/-! A diameter bound for the second singular value and a three-interval cover for the third. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingularTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
open Singular (Mat sigma basis)
variable {a b c d q r s t L H C K T δ : ℝ} {x y u v : R3} {J E : Set ℝ}
  {B V : ℝ → Mat}
set_option synthInstance.maxSize 8192

theorem Leg.diameter (h : Leg B V a b c C L) (g : Scale c C L δ K q)
    (ht : t ∈ Icc a b) (hs : s ∈ Icc a b)
    (i : sigma (B t) 1 ≤ r) (j : sigma (B s) 1 ≤ r)
    (short : |t-s| ≤ δ) : |t-s| ≤ K*r := by
  by_contra! sep
  obtain ⟨x,hx,hy⟩ := shared _ _ i j
  have e := h.diag g ht hx (g.radius short sep)
  have f := (le_abs_self _).trans (h.off g ht hs hx hy short sep)
  have a := (abs_real_inner_le_norm (V t x) (V t x - V s x)).trans
    (mul_le_mul (h.unit ht hx.1) (h.lipschitz hs ht hx.1) (norm_nonneg _) h.cn)
  rw [inner_sub_right,real_inner_self_eq_norm_sq,←mul_assoc] at a
  have z := (le_abs_self _).trans (a.trans
    ((mul_le_mul_of_nonneg_left short (mul_nonneg h.cn h.ln)).trans g.length))
  linarith only [e,f,z,g.qp]

def Bad (B : ℝ → Mat) (J : Set ℝ) (r : ℝ) := {t ∈ J | sigma (B t) 2 ≤ r}

theorem Leg.cover (h : Leg B V a b c C L) (g : Scale c C L δ K q)
    (sub : J ⊆ Icc a b) (short : ∀ t ∈ J, ∀ s ∈ J, |t-s| ≤ δ) (r : ℝ) :
    Three (Bad B J r) (K*r) := by
  apply three_of_pack
  intro f hf sep
  choose x hx using fun i => minimum (B (f i)) (hf i).2
  have mem (i) := sub (hf i).1
  have sh (i j) := short _ (hf i).1 _ (hf j).1
  apply no_four (fun i => V (f i) (x i)) g.qp
  · intro i
    obtain ⟨j,ij⟩ := exists_ne i
    have v := h.diag g (mem i) (hx i) (g.radius (sh i j) (sep i j (Ne.symm ij)))
    linarith only [v,g.qp]
  exact fun i j n => h.off g (mem i) (mem j) (hx i) (hx j) (sh i j) (sep i j n)

theorem Leg.length (h : Leg B V a b c C L) (g : Scale c C L δ K q)
    (sub : J ⊆ Icc a b) (short : ∀ t ∈ J, ∀ s ∈ J, |t-s| ≤ δ) (rn : 0 ≤ r) :
    volume (Bad B J r) ≤ ENNReal.ofReal (6*(K*r)) :=
  (h.cover g sub short r).volume (mul_nonneg g.kp.le rn)

end
end CoulombR12.SingularTimes
