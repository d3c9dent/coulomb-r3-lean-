import CoulombR12.Scales.Powers

/-! All cycle tests have a single positive lower threshold and a common finite length bound. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Scales
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open CoulombR3.Section3.Pins
open CoulombR3.Section3.Pins.Powers (fine wide fine_bounds wide_pos)
variable {r : Coordinates.Range} {ε v x : ℝ} {i g j z : ℕ}
attribute [local irreducible] Powers.wide Powers.fine Coordinates.Range.g
  Coordinates.Range.R Sync.size
open Sync (size)

def Floor (r : Coordinates.Range) (b : ℝ) :=
  ∀ i ≤ r.g, ∀ j < r.J, lo r i j ≤ 1/100 ∧ b ≤ hi r i j

theorem tests (r : Coordinates.Range) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ Floor r b₀ ∧ ∃ k : ℕ, ∀ i ≤ r.g, ∀ j < r.J,
      let b := hi r i j
      let a := lo r i j
      0 < a ∧ a < r.α ∧ b₀ ≤ b ∧ 0 < b ∧ b < r.p.lam/10 ∧ size r.g b ≤ k ∧
        a < b ∧ a*(size r.g b : ℝ) < min r.α (1/100) := by
  let J := Finset.range (r.g+1) ×ˢ Finset.range r.J
  let b := fun y : ℕ × ℕ => hi r y.1 y.2
  have z : J.Nonempty := ⟨(0,0),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _),Finset.mem_range.mpr r.active⟩⟩
  obtain ⟨u,_,lower⟩ := J.exists_min_image b z
  have mem (i) (h : i ≤ r.g) (j) (a : j < r.J) : (i,j) ∈ J :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr a⟩
  refine ⟨b u,wide_pos r.ha (shrink_pos r (pos r u.1)) r.g u.2,?_,J.sup (fun y => size r.g (b y)),?_⟩
  · intro i x j y
    exact ⟨by linarith only [(bounds r i j).2.1,first_upper r i j,unit r],lower _ (mem i x j y)⟩
  intro i x j y B a
  obtain ⟨ap,ab,aa,prod⟩ := bounds r i j
  refine ⟨ap,aa,lower _ (mem i x j y),ap.trans ab,?_,Finset.le_sup
    (f:=fun y => size r.g (b y)) (mem i x j y),ab,prod⟩
  exact (first_upper r i j).trans_lt (by linarith only [r.p.hnu_lt,r.p.hlam_pos])

lemma floor_exists (r : Coordinates.Range) : ∃ b, 0 < b ∧ Floor r b := by
  obtain ⟨b,bb,f,_⟩ := tests r
  exact ⟨b,bb,f⟩


end
end CoulombR12.Scales
