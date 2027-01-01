import CoulombR12.Response.Coordinates
import CoulombR3.Section3.RestorePair

/-! R12, restoration. Subtract the fields along two histories. The only second derivative estimate used is a spatial translation bound. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restore
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Restoration (dx dv err edgeX dy dw distE single kick edge_eq swap one_cont kick_le kick_cont
  vc xc move move_pair Stays arc_response multiplier apart inflate)
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {B : VlasovBackground}
    {a M d Z D Y C v σ R L : ℝ} {k b : ℕ} {w : Coordinates.Range}
    {i₀ j₀ l : Fin n} {s t₀ u : ℝ} {e : Sym2 (Fin n)}

/-- Translation estimate used after subtracting the fields within a slow pair. -/
def Curvature (B : VlasovBackground) :=
  ∀ t ∈ Icc 0 B.T, ∀ x y z : R3,
    ‖(B.E t (x+z)-B.E t x) - (B.E t (y+z)-B.E t y)‖ ≤ B.L0 * ‖z‖ * ‖x-y‖

lemma translate {E₀ : R3 → R3} {J₀ : R3 → R3 →L[ℝ] R3} {H₀ : R3 → R3 →L[ℝ] R3 →L[ℝ] R3}
    (de : ∀ u, HasFDerivAt E₀ (J₀ u) u) (dj : ∀ u, HasFDerivAt J₀ (H₀ u) u)
    (bh : ∀ u, ‖H₀ u‖ ≤ C) (x y z : R3) :
    ‖(E₀ (x+z)-E₀ x) - (E₀ (y+z)-E₀ y)‖ ≤ C * ‖z‖ * ‖x-y‖ := by
  let G := fun u => E₀ (u+z) - E₀ u
  have dg (u : R3) : HasFDerivAt G (J₀ (u+z)-J₀ u) u := by
    have q := (de (u+z)).comp u ((hasFDerivAt_id (𝕜:=ℝ) u).add_const z)
    have d := q.sub (de u)
    simp only [ContinuousLinearMap.comp_id] at d
    exact d
  have bnd (u : R3) : ‖J₀ (u+z) - J₀ u‖ ≤ C * ‖z‖ := by
    simpa using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun v _ => (dj v).hasFDerivWithinAt) (fun v _ => bh v)
      convex_univ (mem_univ u) (mem_univ (u+z))
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u _ => (dg u).hasFDerivWithinAt) (fun u _ => bnd u)
    convex_univ (mem_univ y) (mem_univ x)

theorem curvature {b : ℝ} (S : FlowData a b) : Curvature S.base := by
  intro t ht x y z
  change t ∈ Icc 0 b at ht
  change ‖(S.field.value t (x+z)-S.field.value t x) -
    (S.field.value t (y+z)-S.field.value t y)‖ ≤ S.M * ‖z‖ * ‖x-y‖
  simp only [S.e_eq ht]
  exact translate (S.de t ht) (S.dj t ht) (S.bh t ht) x y z

def inc (B : VlasovBackground) (s : ℝ) (x y : R3) := B.E s (x+y) - B.E s x

lemma inc_lip (B : VlasovBackground) (s : ℝ) (x y z : R3) :
    ‖inc B s x y - inc B s x z‖ ≤ B.L0 * ‖y-z‖ := by
  simp only [inc,sub_sub_sub_cancel_right]
  simpa using B.hE_lip_global s (x+y) (x+z)

lemma inc_cont {I : Set ℝ} {x y : ℝ → R3}
    (s : I ⊆ Icc 0 B.T) (cx : ContinuousOn x I) (cy : ContinuousOn y I) :
    ContinuousOn (fun u => inc B u (x u) (y u)) I :=
  (B.hE_cont.comp (continuousOn_id.prodMk (cx.add cy)) (fun _ h => ⟨s h,trivial⟩)).sub
    (B.hE_cont.comp (continuousOn_id.prodMk cx) (fun _ h => ⟨s h,trivial⟩))

def bg (B : VlasovBackground) (P Q : GroupSystem n) (i : Fin n) (u : ℝ) :=
  B.E u (P.x i u) - B.E u (Q.x i u)
def resid (B : VlasovBackground) (P Q : GroupSystem n) (i : Fin n) (s t : ℝ) :=
  dv P Q i t - dv P Q i s - ∫ u in s..t, bg B P Q i u
def excess (B : VlasovBackground) (P Q : GroupSystem n) (i j : Fin n) (s t : ℝ) :=
  resid B P Q i s t - resid B P Q j s t - (2:ℝ) • ∫ u in s..t, kick P Q i j u

def isolated (B : VlasovBackground) (P Q : GroupSystem n) (i j : Fin n) (M : ℝ) :=
  ∀ s ∈ common P Q, ∀ u ∈ common P Q,
    ‖resid B P Q i s u - ∫ r in s..u, kick P Q i j r‖ ≤ M

lemma difference (h : isolated B P Q i₀ j₀ M) (h' : isolated B P Q j₀ i₀ M)
    (hs : s ∈ common P Q) (hu : u ∈ common P Q) :
    ‖excess B P Q i₀ j₀ s u‖ ≤ 2*M := by
  have t := h' s hs u hu
  rw [show kick P Q j₀ i₀ = fun r => -kick P Q i₀ j₀ r from funext (fun _ => swap),
    intervalIntegral.integral_neg] at t
  have a := (norm_sub_le ..).trans (add_le_add (h s hs u hu) t)
  rw [two_mul]
  unfold excess
  rw [two_smul]
  convert a using 2
  abel

lemma drop_field (B : VlasovBackground) (y : Stays P Q i₀ Y)
    (hs : s ∈ common P Q) (hu : u ∈ common P Q) :
    ‖∫ r in s..u, bg B P Q i₀ r‖ ≤ B.L0*Y*|u-s| :=
  intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr =>
    (B.hE_lip_global r _ _).trans (mul_le_mul_of_nonneg_left
      (y.x (uIcc_subset_Icc hs hu (uIoc_subset_uIcc hr))) B.hL0))

lemma bare (y : Stays P Q i₀ Y) (z : Stays P Q j₀ Y)
    (h : isolated B P Q i₀ j₀ M) (h' : isolated B P Q j₀ i₀ M)
    (hs : s ∈ common P Q) (hu : u ∈ common P Q) (start : dw P Q i₀ j₀ s = 0) :
    ‖dw P Q i₀ j₀ u - ∫ r in s..u, (2:ℝ) • kick P Q i₀ j₀ r‖ ≤
      2*M+2*(B.L0*Y)*|u-s| := by
  have e : dw P Q i₀ j₀ u - (∫ r in s..u, (2:ℝ) • kick P Q i₀ j₀ r) =
      excess B P Q i₀ j₀ s u + ((∫ r in s..u, bg B P Q i₀ r) - ∫ r in s..u, bg B P Q j₀ r) := by
    rw [← sub_zero (dw P Q i₀ j₀ u),← start,intervalIntegral.integral_smul]
    unfold excess resid dw
    abel
  rw [e,mul_assoc 2 (B.L0*Y),two_mul (B.L0*Y*|u-s|)]
  exact (norm_add_le ..).trans (add_le_add (difference h h' hs hu)
    ((norm_sub_le ..).trans (add_le_add (drop_field B y hs hu) (drop_field B z hs hu))))

def radial (B : VlasovBackground) (P Q : GroupSystem n) (i j : Fin n) (u : ℝ) :=
  inc B u (Q.x j u) (edgeX P i j u) - inc B u (Q.x j u) (edgeX Q i j u)
def changeBase (B : VlasovBackground) (P Q : GroupSystem n) (i j : Fin n) (u : ℝ) :=
  inc B u (P.x j u) (edgeX P i j u) - inc B u (Q.x j u) (edgeX P i j u)
def load (B : VlasovBackground) (P Q : GroupSystem n) (i j : Fin n) (u : ℝ) :=
  (2:ℝ) • kick P Q i j u + radial B P Q i j u

lemma split_field (B : VlasovBackground) (P Q : GroupSystem n) (i j : Fin n) (u : ℝ) :
    bg B P Q i u - bg B P Q j u = radial B P Q i j u + changeBase B P Q i j u := by
  have e (a b : R3) : a+(b-a) = b := by abel
  simp only [bg,radial,changeBase,inc,edgeX,e]
  abel

lemma price (T : Twin P Q) (B : VlasovBackground) (ne : i₀ ≠ j₀) (hu : u ∈ common P Q) :
    ‖load B P Q i₀ j₀ u‖ ≤ (2*T.K s(i₀,j₀) u+B.L0)*‖dy P Q i₀ j₀ u‖ := by
  unfold load
  refine le_trans (norm_add_le ..) ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),add_mul,mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (kick_le T ne hu) (by norm_num)) ?_
  rw [edge_eq]
  exact inc_lip B u _ _ _

lemma shift_price (cur : Curvature B) (fit : duration P Q ≤ B.T)
    (h : ∀ r ∈ common P Q, ‖edgeX P i₀ j₀ r‖ ≤ R)
    (hu : u ∈ common P Q) (q : ‖dx P Q j₀ u‖ ≤ Y) :
    ‖changeBase B P Q i₀ j₀ u‖ ≤ B.L0 * R * Y := by
  have m := h u hu
  apply le_trans (cur u ⟨hu.1,hu.2.trans fit⟩ (P.x j₀ u) (Q.x j₀ u) (edgeX P i₀ j₀ u))
  exact mul_le_mul (mul_le_mul_of_nonneg_left m B.hL0) q (norm_nonneg _)
    (mul_nonneg B.hL0 ((norm_nonneg _).trans m))

lemma one_x (p : Physical P) (i : Fin n) : ContinuousOn (P.x i) (Icc 0 P.t₁) := by
  rw [← p.zero]; exact P.hx_cont i

variable (T) (fit : duration P Q ≤ B.T)
include T fit

lemma bg_cont (i : Fin n) : ContinuousOn (bg B P Q i) (common P Q) :=
  (B.hE_cont.comp (continuousOn_id.prodMk ((one_x T.l i).mono PinMoment.left))
    (fun _ h => ⟨⟨h.1,h.2.trans fit⟩,trivial⟩)).sub
  (B.hE_cont.comp (continuousOn_id.prodMk ((one_x T.r i).mono PinMoment.right))
    (fun _ h => ⟨⟨h.1,h.2.trans fit⟩,trivial⟩))

lemma radial_cont (i j : Fin n) : ContinuousOn (radial B P Q i j) (common P Q) := by
  have x : common P Q ⊆ Icc 0 B.T := Icc_subset_Icc_right fit
  have y := (one_x T.r j).mono (PinMoment.right (P:=P))
  exact (inc_cont x y (((one_x T.l i).sub (one_x T.l j)).mono PinMoment.left)).sub
    (inc_cont x y (((one_x T.r i).sub (one_x T.r j)).mono PinMoment.right))

lemma load_cont (i j : Fin n) : ContinuousOn (load B P Q i j) (common P Q) :=
  ((continuousOn_const (c:=(2:ℝ))).smul (kick_cont T i j)).add (radial_cont T fit i j)

lemma identity (i j : Fin n) (hs : s ∈ common P Q) (ht : t₀ ∈ common P Q) :
    dw P Q i j t₀ - dw P Q i j s - (∫ r in s..t₀, load B P Q i j r) =
      excess B P Q i j s t₀ + ∫ r in s..t₀, changeBase B P Q i j r := by
  have sub := uIcc_subset_Icc hs ht
  have ci := ((bg_cont T fit i).mono sub).intervalIntegrable (μ:=volume)
  have cj := ((bg_cont T fit j).mono sub).intervalIntegrable (μ:=volume)
  have ck := ((kick_cont T i j).mono sub).intervalIntegrable (μ:=volume)
  have cr := ((radial_cont T fit i j).mono sub).intervalIntegrable (μ:=volume)
  have eq : changeBase B P Q i j = fun r =>
      (bg B P Q i r - bg B P Q j r) - radial B P Q i j r := by
    funext r; rw [split_field]; abel
  have q : IntervalIntegrable (fun r => (2:ℝ) • kick P Q i j r) volume s t₀ := ck.smul (2:ℝ)
  unfold load excess resid dw
  rw [eq, intervalIntegral.integral_sub (ci.sub cj) cr,intervalIntegral.integral_sub ci cj,
    intervalIntegral.integral_add q cr,intervalIntegral.integral_smul]
  abel

end
end CoulombR12.Restore
