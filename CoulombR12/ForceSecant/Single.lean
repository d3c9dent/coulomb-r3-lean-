import CoulombR12.ForceSecant.Integrated

/-! The integrated two-term comparison for a single particle outside the exceptional set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceSecant
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}
variable {U H : Finset (Fin n)} {J : Set ℝ}
open ForceDetails BulkDetails
variable {f : Fin n → Fin n} {W w L u q r : ℝ}

def hits (P : GroupSystem n) (S : CharacteristicSample B n Ω) (ω : Ω)
    (i : Fin n) (R : ℝ) (J : Set ℝ) :=
  probeHits (P.x i) (P.v i) (fun j t => S.Y j t ω) (fun j t => S.U j t ω) R J

def offset (B : VlasovBackground) (P : GroupSystem n) (A β : ℝ) (f : Fin n → Fin n)
    (j : Fin n) := delta B β (bulkWeight P B.T A j (f j)) n

theorem single (p : IsPhysicalSystem B S ω s P) (np : 3 ≤ n) (rp : 0 < R)
    (ap : 0 < A) (a1 : A ≤ 1)
    (l : J ⊆ Icc 0 s) (mj : MeasurableSet J)
    (adm : IsBulkAdmissible (bulkStrongGraph P B.T A β) (bulkK0 β) i U)
    (out : j ∉ aside P B.T A β i U f (hits P S ω i R J))
    (ne : f j ≠ j) (up : 0 ≤ u) (small : u ≤ R) (ls : ratio B β / probeLog n ≤ 1/4)
    (sh : ∀ t ∈ J, ‖P.x j t-S.Y j t ω‖ ≤ u + offset B P A β f j)
    (inv : ∀ t ∈ J, (P.r i j t)⁻¹ ≤ Real.sqrt (bulkTraceConst B β)*
      Real.sqrt (A*n*probeLog n*bulkWeight P B.T A i j)) :
    error P S ω i U R J j ≤
      12*u*((n:ℝ)⁻¹*third P S ω i R J j) + 96*(offset B P A β f j*P.D_int i j J) := by
  obtain ⟨h,a,e,smallw⟩ := outside p adm out
  obtain ⟨_,_,h₀,h₁,_,cls⟩ := isPhysical_facts p
  have nn := bulkWeight_nonneg_of_physical B S ω s P p ap np
  have one : 1 < n := by omega
  have rn : 0 ≤ ratio B β / probeLog n := div_nonneg
    (mul_nonneg (prefactor_nn _ _) (Real.sqrt_nonneg _)) (probeLog_pos one).le
  refine integrated p rp l mj e (fun _ ht => (nonhit rp h ht).2.2) ?_
  intro t ht
  obtain ⟨d₁,d₂,cut⟩ := nonhit rp h ht
  have hr : 0 < P.r i j t := P.hsep i j (by rw [cls]) e.symm t
    (by simpa [GroupSystem.J,h₀,h₁] using l ht)
  have b := ratio_bound one a1 hr (nn i j e.symm) (nn j (f j) ne.symm)
    (inv t ht) (fun c => (smallw c).2)
  have q₀ := d₁.trans_lt d₂
  have cmp := compare (x:=P.x i t) (y:=P.x j t) (z:=S.Y j t ω) small q₀.le (sh t ht) b rn ls
  exact pointwise p a e cut ((by positivity : 0 < 10*R).trans q₀) (sh t ht)
    up (delta_nn _ _ _ _) cmp.2.1 cmp.2.2

end
end CoulombR12.ForceSecant
