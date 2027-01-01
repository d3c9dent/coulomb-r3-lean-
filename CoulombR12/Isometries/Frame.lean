import CoulombR12.Isometries.Pair

/-! Covariance of the Vlasov equation, including the sign change under time reversal. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Isometries
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
variable {U V : R3 ≃ₗᵢ[ℝ] R3} {I : Initial} {p : PhasePoint → ℝ}
set_option synthInstance.maxSize 8192

/-- The time and space maps used for rotations and time reversal. -/
structure Frame (T : ℝ) where
  U : R3 ≃ₗᵢ[ℝ] R3
  V : R3 ≃ₗᵢ[ℝ] R3
  sign : ℝ
  τ : ℝ → ℝ
  closed : MapsTo τ (Icc 0 T) (Icc 0 T)
  interior : MapsTo τ (Ioo 0 T) (Ioo 0 T)
  d : ∀ t, HasDerivAt τ sign t
  vel : ∀ v, U v = sign • V v
  force : ∀ x, V x = sign • U x

namespace Frame
variable (F : Frame T)

def Y (y : ℝ × PhasePoint) := (F.τ y.1,pair F.U F.V y.2)
def lin := (F.sign • ContinuousLinearMap.id ℝ ℝ).prodMap
  (pair F.U F.V).toContinuousLinearMap

lemma deriv (y : ℝ × PhasePoint) : HasFDerivAt F.Y F.lin y := by
  have i : HasFDerivAt F.τ (F.sign • ContinuousLinearMap.id ℝ ℝ) y.1 := by
    have k : ContinuousLinearMap.toSpanSingleton ℝ F.sign =
        F.sign • ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro x
      exact mul_comm x _
    rw [← k]
    exact F.d y.1
  exact (i.comp y (ContinuousLinearMap.fst ℝ ℝ PhasePoint).hasFDerivAt).prodMk
    ((pair F.U F.V).hasFDerivAt.comp y (ContinuousLinearMap.snd ℝ ℝ PhasePoint).hasFDerivAt)

lemma maps : MapsTo F.Y (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) :=
  fun _ h => ⟨F.closed h.1,trivial⟩
lemma cont : Continuous F.Y := continuous_iff_continuousAt.mpr fun y => (F.deriv y).continuousAt

def read (P : Density T) (t : ℝ) (z : PhasePoint) := P.f (F.τ t) (pair F.U F.V z)

lemma vector (P : Density T) (t : ℝ) (z : PhasePoint) :
    F.lin (1,z.2,selfField (F.read P) t z.1) =
      F.sign • ((1,(pair F.U F.V z).2,selfField P.f (F.τ t) (pair F.U F.V z).1) : ℝ × PhasePoint) := by
  have g := field F.U F.V (g:=F.read P) (f:=P.f) (s:=t) (t:=F.τ t) (fun _ => rfl) z.1
  change (F.sign*(1:ℝ),F.U z.2,F.V (selfField (F.read P) t z.1)) =
    (F.sign*(1:ℝ),F.sign • F.V z.2,F.sign • selfField P.f (F.τ t) (F.U z.1))
  rw [F.vel z.2,F.force (selfField (F.read P) t z.1),g]

def first (P : Density T) : Tower.First T where
  f := F.read P
  fc := P.fc.comp F.cont.continuousOn F.maps
  df t z := (P.df (F.τ t) (pair F.U F.V z)).comp F.lin
  derivative t ht z := by
    have q : HasFDerivAt (uncurry P.f) (P.df (F.τ t) (pair F.U F.V z)) (F.Y (t,z)) :=
      P.derivative (F.τ t) (F.interior ht) (pair F.U F.V z)
    exact q.comp (t,z) (F.deriv _)
  vlasov t ht z := by
    rw [ContinuousLinearMap.comp_apply,F.vector,map_smul,P.vlasov _ (F.interior ht),smul_zero]
  phaseD t z := (P.phaseD (F.τ t) (pair F.U F.V z)).comp
    (pair F.U F.V).toContinuousLinearMap
  phaseDeriv t ht z := (P.phaseDeriv (F.τ t) (F.closed ht) (pair F.U F.V z)).comp z (pair F.U F.V).hasFDerivAt
  phaseC := (P.phaseC.comp F.cont.continuousOn F.maps).clm_comp continuousOn_const
  compact := ⟨P.c₀,fun _ ht z k => (norm F.U F.V z).symm.trans_le
    (P.jet.supp _ (F.closed ht) _ k)⟩

end Frame

end
end CoulombR12.Isometries
