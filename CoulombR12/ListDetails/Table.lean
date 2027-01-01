import CoulombR12.ListDetails.Grid

/-! Every row realizes the full printed list, with the global minimum and maximum taken over the entire collection, and supplies the reduction table. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.ListDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open CoulombR3.Section2 SimpleGraph Sync Reduction PaperPowers Scales
attribute [local irreducible] firstRank Sync.size Coordinates.Range.g Coordinates.Range.R
  Pins.Powers.wide Pins.Powers.fine Scales.levels
variable {J₀ i j k : ℕ} {ψ ε τ e b η γ d₂ : ℝ} {w : Coordinates.Range}
set_option synthInstance.maxSize 8192

theorem profile (h : Earlier w J₀ ψ e) (v : Later w b τ η ε γ d₂ e)
    (f : Floor w b)
    (m : IsGreatest ((fun y : ℕ × ℕ => Sync.size w.g (hi w y.1 y.2)) ''
        (Index w : Set (ℕ × ℕ))) k) (i : ℕ) (r : i ≤ w.g) :
    w.J = 4*w.g+10 ∧
    (∀ j < w.J, b ≤ hi w i j ∧ hi w i j < w.p.lam/10 ∧
      0 < lo w i j ∧ lo w i j < w.α ∧ lo w i j < hi w i j ∧
      Sync.size w.g (hi w i j) ≤ k ∧
      lo w i j * (Sync.size w.g (hi w i j) : ℝ) ≤ 1/100) ∧
    ForestRules.Table w.g k (lo w i) (hi w i) w.α b (maximum w) := by
  have a (j : ℕ) : hi w i j < w.p.lam/10 :=
    (first_upper w i j).trans_lt (by linarith only [w.p.hnu_lt,w.p.hlam_pos])
  have z (j : ℕ) (t : j < w.J) : Sync.size w.g (hi w i j) ≤ k :=
    m.2 ⟨(i,j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr t⟩,rfl⟩
  have c := (grid (k:=k) h v).2.2.1
  refine ⟨c,?_,?_,?_⟩
  · intro j t
    obtain ⟨p,d,o,x⟩ := bounds w i j
    exact ⟨(f i r j t).2,a j,p,o,d,z j t,(x.trans_le (min_le_right ..)).le⟩
  · intro j t
    have u : j < w.J := by omega
    obtain ⟨p,d,o,x⟩ := bounds w i j
    exact ⟨p,o,(f i r j u).2,p.trans d,greatest w i j,z j u⟩
  · exact (first_upper w 0 0).trans_lt (by linarith [unit w])

end
end CoulombR12.ListDetails
