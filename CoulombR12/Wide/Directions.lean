import CoulombR12.Wide.Amount

/-! The linear response on translated pairs of coordinate axes. -/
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

abbrev Space := Launch × ℝ
abbrev Square := ℝ × ℝ

def dir : Axis → Space
  | none => ((0,0),1)
  | some none => ((1,0),0)
  | some (some m) => ((0,axis m),0)

lemma dir_norm (i : Axis) : ‖dir i‖ = 1 := by
  rcases i with _|(_|m) <;> simp [dir,Prod.norm_def]

def layout (i k : Axis) (x : Square) := x.2 • dir i + x.1 • dir k

lemma layout_cont (i k : Axis) : Continuous (layout i k) :=
  (continuous_snd.smul continuous_const).add (continuous_fst.smul continuous_const)

lemma layout_bound (i k : Axis) (x : Square) : ‖layout i k x‖ ≤ |x.2|+|x.1| := by
  apply (norm_add_le ..).trans
  simp [norm_smul,dir_norm]

lemma layout_diff (i k : Axis) (h : Space) (x y : Square) :
    (h+layout i k y)-(h+layout i k x) = layout i k (y-x) := by
  simp only [layout,Prod.fst_sub,Prod.snd_sub,sub_smul]
  abel

def effect (P : Density T) (z : PhasePoint) (a : ℝ) (w : R3) (Y : Piece)
    (s : ℝ) (h : Space) : R3 :=
  h.2 • jump P (site P z a).1 (shifted P z a w) Y.1 s +
    dPos P a s (start P z a w) (h.1.1 • (-w),h.1.2)

def col (P : Density T) (z : PhasePoint) (l : Launch) (Y : Piece) (s : ℝ) :=
  posColumn P (site P z l.1) (shifted P z l.1 l.2) Y.1 s

lemma effect_dir (P : Density T) (z : PhasePoint) (a : ℝ) (w : R3) (Y : Piece)
    (s : ℝ) (i : Axis) : effect P z a w Y s (dir i) = col P z (a,w) Y s i := by
  have v : (site P z a).2 - shifted P z a w = -w := by unfold site Rank.shifted; simp
  rcases i with _|(_|m) <;>
    simp only [effect,dir,col,posColumn,vector,one_smul,zero_smul,Prod.mk_zero_zero,Prod.fst_zero,Prod.snd_zero,
      map_zero,add_zero,zero_add,v] <;> rfl

lemma effect_layout (P : Density T) (z : PhasePoint) (a : ℝ) (w : R3) (Y : Piece)
    (s : ℝ) (i k : Axis) (x : Square) :
    effect P z a w Y s (layout i k x) =
      x.2 • col P z (a,w) Y s i + x.1 • col P z (a,w) Y s k := by
  rw [←effect_dir,←effect_dir]
  let h : Space → PhasePoint := fun c => (c.1.1 • (-w),c.1.2)
  have e : h (layout i k x) = x.2 • h (dir i) + x.1 • h (dir k) := by
    ext1 <;> simp only [h,layout,Prod.fst_add,Prod.snd_add,Prod.smul_snd,Prod.smul_fst,
      smul_eq_mul,mul_smul,add_smul]
  unfold effect
  rw [show ((layout i k x).1.1 • (-w),(layout i k x).1.2) =
    x.2 • h (dir i) + x.1 • h (dir k) from e,map_add,map_smul,map_smul]
  simp only [layout,Prod.snd_add,Prod.smul_snd,smul_eq_mul,add_smul,mul_smul,smul_add,h]
  abel

end
end CoulombR12.Wide
