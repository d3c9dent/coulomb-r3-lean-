import CoulombR3.Section2.RankCore

/-! The strict cube-root deficit, including the two-part split and the missing coordinate when h = g. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RankDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {p K R g h d f : ℕ}
set_option synthInstance.maxSize 8192

def cube (g j : ℕ) : ℝ := ((j:ℝ)/g)^(1/3:ℝ)

lemma fifth (hg : 0 < g) (hgh : g ≤ 5*h) : (1:ℝ)/5 ≤ h/g := by
  have a : (g:ℝ) ≤ 5*h := by exact_mod_cast hgh
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma half (hg : 0 < g) (hgh : g ≤ 5*h) : 1/2 < cube g h := by
  have a := fifth hg hgh
  have b : (1:ℝ)/8 < h/g := by linarith
  have l := Real.rpow_lt_rpow (by norm_num) b (by norm_num : (0:ℝ) < 1/3)
  have z : ((1:ℝ)/8)^(1/3:ℝ) = 1/2 := by
    rw [show (1:ℝ)/8 = (1/2:ℝ)^3 by norm_num,
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  rwa [z] at l

theorem two_loss {i j : ℕ} (hg : 0 < g) (hi : g ≤ 5*i) (hj : g ≤ 5*j) :
    (1-cube g i)+(1-cube g j) < 1 := by
  linarith only [half hg hi,half hg hj]

def loss (g h d f : ℕ) : ℝ :=
  1-cube g h + ((d-f:ℕ):ℝ)*(1-cube g (g-1)) + (f:ℝ)*(1-cube g (g-2))

theorem chain_loss (hg : 5 ≤ g) (hhg : h ≤ g) (hgh : g ≤ 5*h)
    (hd : 2 ≤ d) (hf : f ≤ d) (df : d+f ≤ g+2*h-3) :
    loss g h d f < 1-cube g h+((d+f:ℕ):ℝ)/(3*g-3) ∧
    1-cube g h+((d+f:ℕ):ℝ)/(3*g-3) ≤ 1-cube g h+(1+2*((h:ℝ)/g))/3 ∧
    1-cube g h+(1+2*((h:ℝ)/g))/3 ≤ 1 := by
  have gp : (0:ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have u := one_sub_cuberoot_lt_one g hg
  have v := one_sub_cuberoot_lt_two g hg
  have a : 1-cube g (g-1) < 1/(3*g-3:ℝ) := by
    unfold cube
    rw [Nat.cast_sub (by omega),Nat.cast_one,sub_div,div_self gp.ne']
    exact u
  have b : 1-cube g (g-2) < 2/(3*g-3:ℝ) := by
    unfold cube
    rw [Nat.cast_sub (by omega),Nat.cast_ofNat,sub_div,div_self gp.ne']
    exact v
  have c : (h:ℝ)/g ≤ 1 := (div_le_one gp).mpr (by exact_mod_cast hhg)
  have z := one_add_two_x_div_three_le_cuberoot (fifth (by omega) hgh) c
  refine ⟨?_,add_le_add_right (df_div_le_scaled g h d f hg hhg hgh df) _,?_⟩
  · have y : ((d-f:ℕ):ℝ)*(1-cube g (g-1)) + (f:ℝ)*(1-cube g (g-2)) <
        ((d-f:ℕ):ℝ)*(1/(3*g-3:ℝ)) + (f:ℝ)*(2/(3*g-3:ℝ)) := by
      rcases lt_or_eq_of_le hf with hlt|heq
      · exact add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left a (by exact_mod_cast Nat.sub_pos_of_lt hlt))
          (mul_le_mul_of_nonneg_left b.le (by positivity))
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left a.le (by positivity))
          (mul_lt_mul_of_pos_left b (by exact_mod_cast (show 0 < f by omega)))
    unfold loss
    rw [Nat.cast_add]
    rw [Nat.cast_sub hf] at y ⊢
    simp only [div_eq_mul_inv] at y ⊢
    linarith only [y]
  · unfold cube
    linarith only [z]

end
end CoulombR12.RankDetails
