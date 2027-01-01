import CoulombR12.Marks.Running

/-! Right continuity at birth and continuity on the later interval,
using a retraction of a fixed square onto the permitted ordered pairs. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Marks
open Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}
open Individual
variable {Λ : Finset ℝ} {ν ε x : ℝ}

def pushA (ℓ t a : ℝ) := min a (t-ℓ)
def pushB (ℓ t a b : ℝ) := max (pushA ℓ t a + ℓ) (min b t)

theorem in_triangle (p : 0 < ℓ) (z : ℓ ≤ t) (x : 0 ≤ a) (_y : 0 ≤ b) :
    pushA ℓ t a ∈ Icc 0 t ∧ pushB ℓ t a b ∈ Icc 0 t ∧
      ℓ ≤ |pushA ℓ t a - pushB ℓ t a b| := by
  have l : pushA ℓ t a ≤ t-ℓ := min_le_right ..
  have h : 0 ≤ pushA ℓ t a := le_min x (sub_nonneg.mpr z)
  have m : pushA ℓ t a + ℓ ≤ pushB ℓ t a b := le_max_left ..
  refine ⟨⟨h,by linarith⟩,⟨by linarith,max_le (by linarith) (min_le_right ..)⟩,?_⟩
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

theorem retraction (h : b ≤ t) (g : ℓ ≤ b-a) :
    pushA ℓ t a = a ∧ pushB ℓ t a b = b := by
  have x : pushA ℓ t a = a := min_eq_left (by linarith)
  rw [pushB,min_eq_left h,x,max_eq_right (by linarith : a+ℓ ≤ b)]
  exact ⟨rfl,rfl⟩

theorem pair_cont {f : ℝ → ℝ} (F : Trace N Q f s) (p : 0 < ℓ) :
    ContinuousOn (fun t => second N Q f t ℓ) (Icc ℓ s) := by
  let g := fun r => height N Q f (clip s r)
  have cg : Continuous g := extend F.time F.cont_height
  let h : ℝ → ℝ × ℝ → ℝ := fun t u =>
    min (g (pushA ℓ t u.1)) (g (pushB ℓ t u.1 u.2))
  have k : Continuous ↿h := by
    change Continuous (fun v : ℝ × ℝ × ℝ =>
      min (g (pushA ℓ v.1 v.2.1)) (g (pushB ℓ v.1 v.2.1 v.2.2)))
    unfold pushB pushA
    fun_prop
  let I := Icc (0:ℝ) s
  have ci : IsCompact I := isCompact_Icc
  refine ((ci.prod ci).continuous_sSup (f:=h) k).continuousOn.congr ?_
  intro t ht
  have l := F.crop (show t ∈ I from ⟨p.le.trans ht.1,ht.2⟩)
  let E := h t '' (I ×ˢ I)
  have high : ∀ y ∈ E, y ≤ second N Q f t ℓ := by
    rintro _ ⟨⟨a,b⟩,⟨u,v⟩,rfl⟩
    have r := in_triangle (a:=a) (b:=b) p ht.1 u.1 v.1
    dsimp only [h,g]
    rw [clip_eq (Icc_subset_Icc_right ht.2 r.1),clip_eq (Icc_subset_Icc_right ht.2 r.2.1)]
    exact l.pair r.1 r.2.1 r.2.2
  have z : 0 < second N Q f t ℓ := by
    have r := in_triangle (a:=0) (b:=0) p ht.1 le_rfl le_rfl
    exact (lt_min (l.hpos r.1) (l.hpos r.2.1)).trans_le (l.pair r.1 r.2.1 r.2.2)
  obtain ⟨a,x,b,y,d,r⟩ := l.ordered_pair z
  have aa := Icc_subset_Icc_right ht.2 x
  have bb := Icc_subset_Icc_right ht.2 y
  have m : second N Q f t ℓ ∈ E := by
    refine ⟨(a,b),⟨aa,bb⟩,?_⟩
    dsimp only [h,g]
    rw [(retraction y.2 d).2,(retraction y.2 d).1,clip_eq aa,clip_eq bb]
    exact r
  exact le_antisymm (le_csSup ⟨_,high⟩ m) (csSup_le ⟨_,m⟩ high)

theorem again_cont (h0 : P.t₀ = 0) (p : 0 < ℓ) (e : LocalEdge P) :
    ContinuousOn (again e ℓ) (Icc ℓ P.t₁) := pair_cont (trace h0 e) p

end Passages.Marks
end
end CoulombR12
