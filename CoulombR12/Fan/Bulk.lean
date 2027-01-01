import CoulombR12.Fan.Family
import CoulombR12.Fan.Directory
import CoulombR12.Fan.Exterior
import CoulombR12.Strong.Physical
import CoulombR3.Section1.BulkInitialSeparation

/-! Physical covering inputs. All geometric estimates in this reduction involve the original dynamics. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

variable {ψ : ℝ}

variable {e : FanEndpointPair} {W : FanWalk n}

variable {w : Fin n → Fin n → ℝ} {hw : ∀ i j, w i j = w j i} {i j : Fin n}
  {walk : Fin m → FanWalk n} {y₀ : Sample n} {C : ℕ}


variable {P : GroupSystem n} {D₀ : ℝ}
def Net (B : IntervalBackground) (n : ℕ) (e : FanEndpointPair) :=
  e.size ≤ bulkKStar β₀ ∧ e.time ∈ Icc 0 B.T ∧
  IsNetGroup B.E B.L0 B.C0 B.Emax (inner n) n e.time e.group.cls e.group

def Approx (P : GroupSystem n) (s D : ℝ) (i : Fin n) (X : ℝ → PhasePoint) :=
  ∀ t ∈ Icc 0 s, ‖(X t).1-P.x i t‖ ≤ D*inner n ∧ ‖(X t).2-P.v i t‖ ≤ D*inner n

structure Match (B : IntervalBackground) (A D : ℝ) (P : GroupSystem n) (y : Sample n)
    (i j : Fin n) (e : FanEndpointPair) : Prop where
  before : e.time ≤ P.t₁
  same : e.left = e.right ↔ i = j
  start : Approx P e.time D i (left e)
  stop : Approx P e.time D j (right e)
  internal : ∀ l, regular (bulkWeight P B.T A) l → Approx P e.time D l (free B (y l))
  hit : ∀ l r, present (bulkWeight P B.T A) l r → ∀ X Z, Approx P e.time D l X →
    Approx P e.time D r Z → hits e.time (scale n) X Z

def Probe (B : IntervalBackground) (Cp : ℝ) (y : Sample n) :=
  probeGood (trial B n) (bulkKStar β₀) Cp (dyadicScaleCount n γ₀) (dyadicScaleList n γ₀) y

def Cover (B : IntervalBackground) (A Cstar Cprobe D : ℝ) (n : ℕ)
    (entry : Fin m → FanEndpointPair) :=
  ∀ (y : Sample n) (P : GroupSystem n),
    (∀ i, supported B (y i)) →
    (∀ i j : Fin n, i ≠ j → (1 : ℝ)/n ≤ ‖(y i).1-(y j).1‖) →
    Probe B Cprobe y → Strong.IsOrbit B y P.t₁ P →
    bulkArmCondition P B.T A ⌊probeLog n⌋₊ Cstar →
    ExtendedTree (bulkWeight P B.T A) (bulkWeight_symm P B.T A) ((n:ℝ)^(2:ℝ)) →
    ∀ i j, ∃ r, Match B A D P y i j (entry r)

set_option maxHeartbeats 1200000 in
theorem fan_bulk_tree {N : ℕ} {P : GroupSystem N} {T A₀ : ℝ}
    (hPN : P.N = N)
    (h : ExtendedTree (bulkWeight P T A₀) (bulkWeight_symm P T A₀) ((N : ℝ) ^ (2 : ℝ))) :
    bulkTreeCondition P T A₀ (bulkK0 β₀) := by
  unfold bulkTreeCondition IsWeightTreeBound
  rw [hPN]
  intro G e he hG _
  refine h _ ?_ G e he hG
  have hm : bulkK0 β₀ ≤ m₀ := by
    rw [bulkK0, m₀_eq_ceil]
    exact Nat.ceil_mono (div_le_div_of_nonneg_right (by norm_num) β₀_pos.le)
  omega

/-- Two endpoints can be put in one test group for speed and separation
bounds, irrespective of their strong-component membership. -/
theorem fan_bulk_speed_sep {N : ℕ} (B : VlasovBackground) (P : GroupSystem N)
    {s : ℝ} {G : SimpleGraph (Fin N)} {kmax : ℕ} {R : ℝ}
    (hPN : P.N = N) (hR : TestGroup.gmConst kmax 1 B.C0 B.Emax ≤ R)
    (hgroups : ∀ U, IsUnionOfOneOrTwoStrongComponents G U → FormsBulkTestGroupOn B P s kmax U) :
    (∀ i t, t ∈ Icc 0 s → ‖P.v i t‖ ≤ R) ∧
      (∀ i j, i ≠ j → ∀ t ∈ Icc 0 s, (R * (N : ℝ))⁻¹ ≤ P.r i j t) := by
  have hg (i j : Fin N) :=
    hgroups (bulkStrongComponent G i ∪ bulkStrongComponent G j) ⟨i, j, rfl⟩
  constructor
  · intro i t ht
    obtain ⟨k, e, TG, _, hk, hmem, h₀, h₁, _, _, hC, hE, hG, _, _, hv, _, _⟩ := hg i i
    obtain ⟨a, ha⟩ := (hmem i).mp (Finset.mem_union_left _ (self_mem_bulkStrongComponent G i))
    have hj : t ∈ TG.J := by simpa only [GroupSystem.J, h₀, h₁] using ht
    have h := (TG.apriori_bounds hk).1 a t hj
    rw [hC, hE, hG, hv a t ht, ha] at h
    linarith [norm_nonneg (TG.x a t)]
  · intro i j hij t ht
    obtain ⟨k, e, TG, _, hk, hmem, h₀, h₁, hN, _, hC, hE, hG, hcls, hx, _, _, _⟩ := hg i j
    obtain ⟨a, ha⟩ := (hmem i).mp (Finset.mem_union_left _ (self_mem_bulkStrongComponent G i))
    obtain ⟨d, hd⟩ := (hmem j).mp (Finset.mem_union_right _ (self_mem_bulkStrongComponent G j))
    have had : TG.sim a d := ⟨by rw [hcls], fun hh => hij (ha.symm.trans ((congrArg e hh).trans hd))⟩
    have hj : t ∈ TG.J := by simpa only [GroupSystem.J, h₀, h₁] using ht
    have h := (TG.apriori_bounds hk).2.2.1 a d had t hj
    have hdist : TG.r a d t = P.r i j t := by
      simp only [GroupSystem.r, hx a t ht, hx d t ht, ha, hd]
    have hr : 0 < P.r i j t := hdist ▸ TG.hsep a d had.1 had.2 t hj
    rw [hC, hE, hG, hdist, hN, hPN] at h
    have hN0 : (0 : ℝ) < N := by rw [← hPN]; exact P.hN
    have hp := inv_anti₀ (inv_pos.mpr (mul_pos hN0 hr)) (h.trans hR)
    rw [inv_inv] at hp
    rw [mul_inv]
    calc
      R⁻¹ * (N : ℝ)⁻¹ ≤ ((N : ℝ) * P.r i j t) * (N : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr hN0.le)
      _ = _ := by field_simp [hN0.ne']

end
end CoulombR12.Fan
