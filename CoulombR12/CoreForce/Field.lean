import CoulombR12.CoreEstimate.Core
import CoulombR12.Prescribed.Stop

/-! Uniform comparison from arbitrary observed dates using the primitive of the residual force. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CoreForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move Returns.Force.go
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (mass impulseError)
open CoreEstimate (Input Motion ActualPair inner)
open Prescribed (spent distance)
variable {β : ℝ} (d : Input cal f β C₇ s H G)
    {Y : IsolatedPair} (l : ActualPair B e G Y)
    (m : Motion B cal f s β K) (ss : f.ss ≤ 1)

open Returns (Force)
open SignedFlight (charge leg)
variable {E : ℝ → R3 → R3} {g : ℝ → R3} {U : Force T}

def includeForce (E : ℝ → R3 → R3) (g : ℝ → R3) := fun t x => E t x + g t

def absorb (X : RoughLeg (Icc 0 T) E g) (ig : IntegrableOn g (Icc 0 T)) :
    RoughLeg (Icc 0 T) (includeForce E g) 0 where
  x := X.x
  v := X.v
  continuous_x := X.continuous_x
  continuous_v := X.continuous_v
  field_integrable := fun s hs t ht => (X.field_integrable s hs t ht).add
    (ig.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable
  x_equation := X.x_equation
  v_equation := by
    intro s hs t ht
    simpa only [includeForce,Pi.zero_apply,add_zero] using X.v_equation s hs t ht

def residual (B : VlasovBackground) (P : GroupSystem n) (i : Fin n) (g : ℝ → R3) :=
  fun t => charge B P i t - g t

def changeField (ph : Actual F.base P) (i : Fin n) (U : Force T) :
    RoughLeg (Icc 0 P.t₁) (includeForce F.base.E U.g) (residual F.base P i U.g) where
  x := P.x i
  v := P.v i
  continuous_x := (leg ph i).continuous_x
  continuous_v := (leg ph i).continuous_v
  field_integrable := fun s hs t ht => ((leg ph i).field_integrable s hs t ht).add
    (U.int.mono_set ((uIcc_subset_Icc hs ht).trans (Icc_subset_Icc_right ph.stop))).intervalIntegrable
  x_equation := (leg ph i).x_equation
  v_equation := by
    intro s hs t ht
    refine ((leg ph i).v_equation s hs t ht).trans (intervalIntegral.integral_congr ?_)
    intro u _
    change F.base.E u (P.x i u) + charge F.base P i u =
      F.base.E u (P.x i u) + U.g u + (charge F.base P i u - U.g u)
    abel

def Follows (F : FlowData a T) (P : GroupSystem n) (i : Fin n) (U : Force T) (D : ℝ) :=
  ∀ s ∈ Icc 0 P.t₁, ∀ t ∈ Icc 0 P.t₁,
    dist (history P t i) (U.go F.toDensity s t (history P s i)) ≤ D

def Small (F : FlowData a T) (P : GroupSystem n) (i : Fin n) (U : Force T) (D : ℝ) :=
  ∀ s ∈ Icc 0 P.t₁, ∀ t ∈ Icc 0 P.t₁, ‖∫ u in s..t, residual F.base P i U.g u‖ ≤ D

def growth (B : VlasovBackground) := 4 * Real.exp (1+B.L0)

lemma follow (ph : Actual F.base P) (dp : 0 ≤ D) (small : Small F P i U D) :
    Follows F P i U (growth F.base * D) := by
  intro s hs t ht
  have up : Icc 0 P.t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ph.stop
  let X := changeField ph i U
  let Y : RoughLeg (Icc 0 T) F.base.E U.g :=
    RoughLeg.ofSpatialFlow (Window.canonical F.toDensity) (up hs) U.int (history P s i)
  have eq (r) (hr : r ∈ Icc 0 T) :
      U.go F.toDensity s r (history P s i) = (Y.x r,Y.v r) := U.go_eq _ (up hs) hr _
  have st := (eq _ (up hs)).symm.trans (U.go_self _ (up hs) _)
  have sub := uIcc_subset_Icc hs ht
  have j : IntegrableOn (residual F.base P i U.g) (uIcc s t) :=
    (((SignedFlight.charge_cont ph i).integrableOn_compact isCompact_Icc).mono_set sub).sub
      (U.int.mono_set (sub.trans up))
  have b := Jump.corrected (τ:=s) zero_le_one F.base.hL0 dp dp
    (X.restrict sub) ((absorb Y U.int).restrict (sub.trans up)) right_mem_uIcc j
    (by intro r _ x y;rw [includeForce,includeForce,add_sub_add_right_eq_sub]
        exact F.base.hE_lip_global _ _ _)
    (fun r hr _ => small _ (sub hr) _ ht) (fun r hr _ => by simpa using small _ (sub hr) _ ht)
    (by
      change ‖P.x i s - Y.x s‖ + ‖P.v i s + _ - Y.v s‖ ≤ D
      have x : Y.x s = P.x i s := congrArg Prod.fst st
      have v : Y.v s = P.v i s := congrArg Prod.snd st
      rw [x,v,sub_self,norm_zero,zero_add,add_sub_cancel_left]
      exact small _ hs _ ht)
  change ‖P.x i t - Y.x t‖ + ‖P.v i t + _ - Y.v t‖ ≤ _ at b
  rw [intervalIntegral.integral_same,add_zero,mul_one] at b
  rw [eq _ (up ht),dist_eq_norm]
  refine (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))).trans (b.trans ?_)
  have y := ph.stop.trans F.base.hT_le_one
  have h : |t-s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2,ht.1],by linarith [ht.2,hs.1]⟩
  have c := F.base.hL0
  refine le_trans ?_ (le_of_eq (show (D+D*(1+2))*Real.exp (1*(1+F.base.L0)) =
    growth F.base * D by rw [growth, one_mul]; ring))
  gcongr

end
end CoulombR12.CoreForce
