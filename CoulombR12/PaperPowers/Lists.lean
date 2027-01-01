import CoulombR12.PaperPowers.Loss

/-! Finite extrema, ceiling formula and the simultaneous inequalities of eq:coordpowers. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PaperPowers
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open CoulombR3.Section4.Rates (below linear coarseRank lastRank positive)
open CoulombR12.Tree (d₀ μ₀ μ₁ ι₀)
attribute [local irreducible] firstRank Sync.size Coordinates.Range.g Coordinates.Range.R
  Pins.Powers.wide Pins.Powers.fine Scales.levels
variable {K G R J₀ i j : ℕ} {δ δ' lam α ψ ε τ ν e : ℝ}

open Scales (levels hi lo maximum Tiny Floor)
variable {w : Coordinates.Range} {d b η γ d₂ : ℝ}

/-- The actual minimum of b_j and maximum of k_j on the G+1 lists.
In particular the later parameters can depend on these two numbers. -/
def Index (w : Coordinates.Range) := Finset.range (w.g+1) ×ˢ Finset.range w.J

theorem extrema (w : Coordinates.Range) :
    ∃ b : ℝ, ∃ k : ℕ, 0 < b ∧
      IsLeast ((fun x : ℕ × ℕ => hi w x.1 x.2) '' (Index w : Set (ℕ × ℕ))) b ∧
      IsGreatest ((fun x : ℕ × ℕ => Sync.size w.g (hi w x.1 x.2)) ''
        (Index w : Set (ℕ × ℕ))) k ∧ Floor w b := by
  let B := fun x : ℕ × ℕ => hi w x.1 x.2
  let L := fun x : ℕ × ℕ => Sync.size w.g (B x)
  have nonempty : (Index w).Nonempty := ⟨(0,0),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _),Finset.mem_range.mpr w.active⟩⟩
  obtain ⟨p,mp,u⟩ := (Index w).exists_min_image B nonempty
  obtain ⟨q,mq,v⟩ := (Index w).exists_max_image L nonempty
  have h := Scales.bounds w p.1 p.2
  refine ⟨B p,L q,h.1.trans h.2.1,⟨⟨p,mp,rfl⟩,?_⟩,⟨⟨q,mq,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact u x hx
  · rintro _ ⟨x,hx,rfl⟩
    exact v x hx
  intro i a j c
  exact ⟨by linarith only [(Scales.bounds w i j).2.1,Scales.first_upper w i j,Scales.unit w],
    u (i,j) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr c⟩)⟩

/-- Coordinates between every consecutive pair. The bound on the
transfer loss holds with a factor two in reserve, uniformly in j. -/
theorem coordinate (h : Earlier w J₀ ψ e) (x : Tiny w ε) (a : i ≤ w.g) :
    w.J = 4*w.g+10 ∧ 0 < levels w (i+1) ∧ levels w (i+1) < levels w i ∧
    hi w i 0 < levels w i / 1000 / 10000 ∧
    (∀ j, j+1 < w.J → hi w i (j+1) < lo w i j/10000) ∧
    ∀ j < w.J, let k := ⌈10^4*((w.g:ℝ)+1)^2 / hi w i j⌉₊
      0 < lo w i j ∧ lo w i j < min (hi w i j) (w.α/k) ∧
      lo w i j*k ≤ w.α ∧
      2*10^7*((J₀:ℝ)+1)*((w.g:ℝ)+1)*(ε+levels w (i+1)) < lo w i j/1000 := by
  let t := Scales.list x i a
  refine ⟨rfl,Scales.pos w _,Scales.mono w (Nat.lt_succ_self _),t.hb1 w.active,
    fun j l => t.hb_step j l,?_⟩
  intro j l k
  obtain ⟨f,g,_,u⟩ := Scales.bounds w i j
  have bp := f.trans g
  have kp : (0:ℝ) < k := by
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  unfold Sync.size at u
  have m : lo w i j*k < w.α := u.trans_le (min_le_left ..)
  refine ⟨f,lt_min g ((lt_div_iff₀ kp).mpr m),m.le,?_⟩
  have b := Scales.at_most w i
  have c := (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (J₀:ℝ)+1)).trans h.level.cells
  have d := (Scales.step_bounds w (Scales.pos w i)).2.2
  rw [← Scales.succ w i] at d
  change 10^12*((w.g:ℝ)+1)*levels w (i+1) ≤ lo w i (w.J-1)*levels w i at d
  have n := (Scales.narrow w i).antitone (show j ≤ w.J-1 by omega)
  have y := x.2.1.trans ((Scales.mono w).antitone (Nat.succ_le_succ a))
  linarith only [f,n,mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (J₀:ℝ)+1),
    mul_le_mul_of_nonneg_left c (Scales.bounds w i (w.J-1)).1.le,
    mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ ((J₀:ℝ)+1)*((w.g:ℝ)+1))]

end
end CoulombR12.PaperPowers
