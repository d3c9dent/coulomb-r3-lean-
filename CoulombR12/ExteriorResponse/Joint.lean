import CoulombR12.ExteriorResponse.Prefixes
import CoulombR12.Centres.Diagonal

/-! The joint coefficient is charged at an arbitrary nonnegative list height. No gap or angular cutoff is required. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ExteriorResponse
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open CoulombR3.Section1 ExteriorBounds

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)

open CycleMix (Active History)


attribute [local irreducible] Sync.size
variable {R : Rules (Fin n)} {m : ℕ}
open Moments (clock spread spread_pos)
variable {C₁ : ℝ} 
open WordBounds

open Diagonal Centres
variable {ν W L : ℝ}

def joint (T : Twin P Q) (B : VlasovBackground) (A : Settings) (ν : ℝ)
    (e : Sym2 (Fin n)) :=
  (Marks.marked B A.ψ (l T e) ∧ primary (l T e) ≤ P.N^(4*ν)) ∧
  (Marks.marked B A.ψ (rgt T e) ∧ primary (rgt T e) ≤ Q.N^(4*ν))

def loss (B : VlasovBackground) (ν : ℝ) := 8*((Pruning.cells B:ℝ)+1)*ν/3

theorem loss_eq (B : VlasovBackground) (ν : ℝ) :
    6*ε + 3*loss B ν = 6*ε + 8*((Pruning.cells B:ℝ)+1)*ν := by
  unfold loss
  ring

lemma loss_le (tiny : w.p.nu < A.ψ/10^8) (low : inflation B A.ψ ≤ 1)
    (hv : ν ≤ w.p.nu) : loss B ν ≤ 1 := by
  have v := mul_lt_mul_of_pos_left (hv.trans_lt tiny) (by positivity : 0 < (Pruning.cells B:ℝ)+1)
  change 100*((Pruning.cells B:ℝ)+1)*(100*A.ψ) ≤ 1 at low
  unfold loss
  linarith only [v,low]

theorem joint_model (x : Dates.Ready D A w.p Λ d M P) (y : Dates.Ready D A w.p Λ d M Q)
    (j : 0 ≤ ν) (a : joint T B A ν e) :
    ∃ p : Model (Pruning.cells B),
      p.extra (T.kE e) (duration P Q) ≤ ENNReal.ofReal (totalC D) ∧
      p.keep (T.kE e) (Icc 0 (duration P Q)) ≤
        ENNReal.ofReal (massC D * (n:ℝ)^(3*loss B ν)) := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := T.size; omega)
  obtain ⟨p,f,m⟩ := Centres.pair (T:=T) (e:=e) x y a.1.1 a.2.1
    (Real.one_le_rpow h (show 0 ≤ 4*ν by positivity))
    (by rw [← T.l.size]; exact a.1.2) (by rw [← T.r.size]; exact a.2.2)
  refine ⟨p,f,m.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (mass_pos D).le))⟩
  rw [← Real.rpow_mul_natCast (zero_le_one.trans h)]
  apply Real.rpow_le_rpow_of_exponent_le h
  push_cast
  unfold loss
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Pruning.cells B)) j]

variable (x : Side w D A Λ d M ε R.H T.size T.l.one)
    (y : Side w D A Λ d M ε R.H T.size T.r.one)
    (g : Allow D w A ε n) (k : Secant B w C)
include x y g k

theorem charges (hj : 0 ≤ ν) : Propagation.Charges R (duration P Q) (uniformC D)
    (2*(C*A.A*Real.log n)) (massC D*(n:ℝ)^(3*loss B ν)) T.kE
    (joint T B A ν) (Centres.joined T B A) := by
  intro J i j p tr q
  let I := Icc 0 (duration P Q)
  let amount := fun e => if e ∈ edges R.H then massC D*(n:ℝ)^(3*loss B ν)
    else 2*(C*A.A*Real.log n)*Centres.joined T B A e
  have exists_p (e : Sym2 (Fin n)) : ∃ a : Model (Pruning.cells B), e ∈ J →
      a.extra (T.kE e) (duration P Q) ≤ ENNReal.ofReal (uniformC D) ∧
      a.keep (T.kE e) I ≤ ENNReal.ofReal (amount e) := by
    by_cases m : e ∈ J
    · by_cases o : e ∈ edges R.H
      · obtain ⟨u,l,h⟩ := joint_model (T:=T) (e:=e) x.data y.data hj (q e m o)
        exact ⟨u,fun _ => ⟨l.trans (ENNReal.ofReal_le_ofReal (le_max_left ..)),
          by simpa only [amount,o,↓reduceIte] using h⟩⟩
      have b := Centres.touch tr m o
      obtain ⟨u,l,h⟩ := Centres.ordinary T e B
      refine ⟨u,fun _ => ⟨?_,?_⟩⟩
      · rw [l]
        refine ENNReal.ofReal_le_ofReal ((crossing (T:=T) x y g b).trans ?_)
        have n₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := T.size; omega)
        exact (Real.rpow_le_one_of_one_le_of_nonpos n₁ (neg_nonpos.mpr w.lower.le)).trans
          (uniformC_one D)
      · unfold Model.keep
        simp_rw [h]
        unfold amount
        rw [ite_eq_right o]
        exact combined (T:=T) (e:=e) x.data y.data x.look y.look k (x.off b) (y.off b)
    exact ⟨Model.single _ 0,fun h => (m h).elim⟩
  choose a pay using exists_p
  refine ⟨_,Model.cells a,fun e m => (pay e m).1,?_,?_⟩
  · intro e m o
    simpa only [Model.keep_eq,amount,o,↓reduceIte] using (pay e m).2
  intro e m o
  simpa only [Model.keep_eq,amount,o,↓reduceIte] using (pay e m).2

end
end CoulombR12.ExteriorResponse
