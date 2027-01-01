import CoulombR12.Propagation.Phase
import CoulombR12.Propagation.Clock

/-! Diagonal propagation for arbitrary piecewise phase clocks. The cell decomposition may be chosen on the actual set of active edges. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Propagation
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open Repeat Sync Reduction.Blocks Exterior Diagonal Repetition
variable {V : Type} [Fintype V] {J₀ : ℕ}
variable {r : Rules V} {s T C L U : ℝ} {k : Kernel V}
    {w : Sym2 V → ℝ}

def Charges (r : Rules V) (s C L U : ℝ) (k : Kernel V) (joint : Sym2 V → Prop)
    (w : Sym2 V → ℝ) :=
  ∀ (J : Family V) {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}, Along r J P →
    (∀ e ∈ J, e ∈ edges r.H → joint e) →
    ∃ (j : ℕ) (d : Cells (Sym2 V) j),
      (∀ e ∈ J, extraMoment k d s e ≤ ENNReal.ofReal C) ∧
      (∀ e ∈ J, e ∉ edges r.H →
        (∫⁻ t in Icc 0 s, adjusted d k e t) ≤ ENNReal.ofReal (L*w e)) ∧
      (∀ e ∈ J, e ∈ edges r.H →
        (∫⁻ t in Icc 0 s, adjusted d k e t) ≤ ENNReal.ofReal U)

theorem multicentre {R : ℕ} {N A c ε α ν : ℝ}
    {joint : Sym2 V → Prop} (q : RangeData r R)
    (hw : ∀ e, 0 ≤ w e)
    (bag : ∀ (J : Family V) {a b : V} {P : (⊤ : SimpleGraph V).Walk a b},
      Along r J P → BagBound r J R N c ε α w)
    (fact : Factorials r.n R A c T C L N ε)
    (hc : 0 ≤ C) (hl : 0 < L) (hA : 0 < A) (hu : 0 ≤ U)
    (hn : 2 ≤ N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ N^ε) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (count : (freeCost T)^2*(1 + overhead r.n R C U T) ≤ N^ε)
    (mk : ∀ e, Measurable (k e))
    (mom : Charges r s C (2*(L*A*Real.log N)) (U*N^(3*ν)) k joint w)
    (bound : ∃ L' : ℝ, 0 ≤ L' ∧ ∀ e t, t ∈ Icc 0 s → k e t ≤ ENNReal.ofReal L') :
    Uniform r s T N ε ν k joint := by
  intro a b P J tr ν' hν' hj u S ht E inst inst' M clock x v X W eq hx hv
  obtain ⟨j,d,fee,ext,ih⟩ := mom J tr (fun _ m i => (hj _ m i).2)
  have uenv : Multi r J (pulled u k) S C (2*(L*A*Real.log N)) (U*N^(3*ν')) w := by
    refine ⟨fun e => ((u e).bound _ (mk e) 0 S).1, j, transport d u,
      fun e m => (transport_moment d u mk e).trans (fee e m),?_⟩
    intro e m
    refine (transport_mass d u mk e).trans ?_
    unfold coin
    split
    · rename_i h
      rw [(hj e m h).1]
      exact ih e m h
    exact ext e m ‹_›
  have vn : 0 ≤ ν' := by rcases hν' with rfl|rfl <;> simp_all only [le_refl]
  have vu : ν' ≤ 1 := by rcases hν' with rfl|rfl <;> linarith
  exact phase_bound tr q uenv hw (bag J tr) fact hc hl hA hu
    ht hn he he1 ha hnε vn vu count eq hx hv (transfer_bounded u J S bound)

end
end CoulombR12.Propagation
