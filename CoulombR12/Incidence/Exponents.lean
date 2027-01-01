import CoulombR12.Incidence.Map

/-! The margin is still strict using the full stopping loss on each of 302 edges. It also covers the second launch test itself. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Incidence
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ}
  {i j v w x y z o : V} {G H : SimpleGraph V} {σ : V → Fin n}
  {a T L N κ : ℝ} {c : Sym2 V}
open CoulombR3.Section3 Sync
open Monitor
variable {r₁ : Coordinates.Range} {E : Finset (Sym2 (Fin n))}
  {g : Sym2 (Fin n) → ℝ} {e f : Sym2 (Fin n)}

lemma margin (h : 1 < N) (m : ℕ) (c : m ≤ 302) :
    N^(1+r₁.δ') < N^(7/10:ℝ) * (N^(7/10:ℝ) * (N^(-2*α₀))^m) := by
  have u : 0 < N := by linarith
  rw [←Real.rpow_mul_natCast u.le,←Real.rpow_add u,←Real.rpow_add u]
  apply Real.rpow_lt_rpow_of_exponent_lt h
  have k : (m:ℝ) ≤ 302 := by exact_mod_cast c
  norm_num [α₀]
  linarith [r₁.hu]

lemma one_hard (h : 1 < N) (b : E.card ≤ 302)
    (s : ∏ j ∈ E, g j ≤ N^(1+r₁.δ')) (l : ∀ j ∈ E, N^(-2*α₀) ≤ g j)
    (u : e ∈ E) (v : f ∈ E) (he : N^(7/10:ℝ) ≤ g e) (hf : N^(7/10:ℝ) ≤ g f) :
    e = f := by
  by_contra z
  have p : f ∈ E.erase e := Finset.mem_erase.mpr ⟨Ne.symm z,v⟩
  let J := (E.erase e).erase f
  have c : J.card ≤ 302 := (Finset.card_le_card
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))).trans b
  have hp : 0 < N := by linarith
  have r : (N^(-2*α₀))^J.card ≤ ∏ j ∈ J, g j := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      fun j hj => l j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
  rw [←Finset.mul_prod_erase _ g u,←Finset.mul_prod_erase _ g p] at s
  exact (margin (r₁:=r₁) h _ c).not_ge <| le_trans
    (mul_le_mul he (mul_le_mul hf r (by positivity) (by exact le_trans (by positivity) hf))
      (by positivity) (by exact le_trans (by positivity) he)) s

end
end CoulombR12.Incidence
