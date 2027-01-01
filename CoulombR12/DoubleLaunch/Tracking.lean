import CoulombR12.DoubleLaunch.Cost

/-! Both moving children are compared with fixed launches on the entire prefix on which a witness exists. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DoubleLaunch
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
open Comparison (monitor Check Represents Grouped region)
open LaunchTest (fine tolerance)
attribute [local irreducible] Density.move
variable {n k m : ℕ} {a T D R C L N c s t r d ℓ κ K α β γ : ℝ}
    {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {P : GroupSystem n} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {D₀ Z : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {H : SimpleGraph (Fin n)} {i j : Fin n}
    {chk : Check F S c d D 0 n}
open ChordData (sharp floorV)
open TreeVolume (here spanR)
open VelocityPath (Smooth errorFee)
open ChordFlight (fee fee₀ Near)
variable {cal : Passages.Angles.Calibration F.base} {b l : ℕ} {χ : ℝ}
    {Q : GroupSystem n} {o : Fin n} {e : RoughPin} {y : PhasePoint}
    {V : ℝ → R3} {X : ℝ → PhasePoint}
open FineGate (Sizes Fit far margin margin₂)
open Passages.Angles (Calibration)
open ChordData (Pin Close)
variable {Y : ℝ → PhasePoint} {μ ν : Measure R3} {U : Set (RoughPin × RoughPin)}
    {z : Fin n} {f : RoughPin} {u : ℝ}
    {line : Bool} {G : Density T}

structure Trace (line : Bool) (w : Coordinates.Range) (cal : Calibration F.base)
    (α : ℝ) (i j z o : Fin n) (P : GroupSystem n) (e f : RoughPin) : Prop where
  bd : Fit P T (spanR F.base w.β)
  left : Smooth F w P j (boxScaleP0 n α)
  right : Smooth F w P i (boxScaleP0 n α)
  base : AnchorPath.Track w cal α P z
  tip : AnchorPath.Track w cal α P o
  first : Pin P j z e
  second : Pin P i (if line then j else o) f
  chord : Close P i (if line then o else j)

def Fits (P : GroupSystem n) (X : ℝ → PhasePoint) (i : Fin n) (D : ℝ) :=
  ∀ t ∈ Icc 0 P.t₁, dist (X t) (history P t i) ≤ D*sharp n

variable (pn : Sizes F w Z α k b l n)

include pn in
lemma agrees (d : P.t₁ ≤ Q.t₁) (x : Near P Q i (sharp n))
    (m : ∀ t ∈ Icc 0 Q.t₁, dist (history Q t i) (X t) ≤ AnchorPath.chart w * boxScaleP0 n α) :
    Fits P X i 2 := by
  intro t h
  rw [dist_comm,two_mul]
  exact (dist_triangle ..).trans (add_le_add (FineGate.near_at x d h)
    ((m _ ⟨h.1,h.2.trans d⟩).trans pn.parent))

lemma Fits.more (h : Fits P X i D) (e : D ≤ C) : Fits P X i C := fun _ t =>
  (h _ t).trans (mul_le_mul_of_nonneg_right e (Real.rpow_nonneg (Nat.cast_nonneg n) _))

include pn in
lemma pass (t : P.t₁ ≤ T) (s : Smooth F w P i (boxScaleP0 n α)) (h : ChordData.Late P i j e)
    (m : Fits P X j L) :
    Fits P (fly F.toDensity X e) i (1+growth F.toDensity*(L+3)) := by
  intro u hu
  exact (FineGate.shift pn t s h.time hu (FineGate.pin_phase h (m _ h.time))).trans_eq (by ring)

include pn in
lemma tracking (h : Trace line w cal α i j z o P e f)
    (m : Fits P X z 2) (c : Fits P Y o 2)
    (l₀ : ChordData.Late P j z e) (l₁ : ChordData.Late P i (if line then j else o) f) :
    Fits P (fly F.toDensity (follow line F.toDensity X Y e) f) i (margin₂ F.toDensity) ∧
    Fits P (target line F.toDensity X Y e) (if line then o else j) (margin₂ F.toDensity) := by
  have a := pass pn h.bd.1.2 h.left l₀ m
  have g := growth_one F.toDensity F.origin.2
  have d : 2 ≤ margin F.toDensity := by unfold margin; linarith
  have v : Fits P (fly F.toDensity X e) j (margin F.toDensity) :=
    a.more (by unfold margin; linarith)
  have t : Fits P (follow line F.toDensity X Y e) (if line then j else o) (margin F.toDensity) := by
    cases line
    · exact c.more d
    exact v
  refine ⟨(pass pn h.bd.1.2 h.right l₁ t).more ?_,?_⟩
  · unfold margin₂
    linarith
  cases line
  · exact v.more (FineGate.margin₂_ge F)
  exact c.more (d.trans (FineGate.margin₂_ge F))

include pn in
lemma meets (h : Trace line w cal α i j z o P e f)
    (m : Fits P X z 2) (c : Fits P Y o 2)
    (l₀ : e ∉ Triangle.cut n) (l₁ : f ∉ Triangle.cut n)
    (r₀ : ‖e.2.2‖ ≤ R) (r₁ : ‖f.2.2‖ ≤ R) :
    (e,f) ∈ hit line F.toDensity X Y R (far n) := by
  have a := Triangle.clear pn.nn h.first l₀
  have b := Triangle.clear pn.nn h.second l₁
  obtain ⟨x,y⟩ := tracking pn h m c a b
  obtain ⟨t,ht,d,_⟩ := h.chord
  have sx := x _ ht
  have sy := y _ ht
  rw [Prod.dist_eq] at sx sy
  have v : dist (P.x i t) (P.x (if line then o else j) t) ≤ here n :=
    (dist_eq_norm ..).trans_le d
  have g := (dist_triangle ..).trans (add_le_add (max_le_iff.mp sx).1
    ((dist_triangle ..).trans (add_le_add v ((dist_comm ..).trans_le (max_le_iff.mp sy).1))))
  refine ⟨⟨⟨a.time.1,a.time.2.trans h.bd.1.2⟩,r₀⟩,⟨⟨b.time.1,b.time.2.trans h.bd.1.2⟩,r₁⟩,
    t,⟨ht.1,ht.2.trans h.bd.1.2⟩,g.trans (le_trans ?_ pn.room)⟩
  have r : sharp n ≤ here n := Real.rpow_le_rpow_of_exponent_le pn.nn (by norm_num)
  have nn := (zero_le_one.trans (FineGate.margin_one F.toDensity)).trans (FineGate.margin₂_ge F)
  have e₀ : 0 ≤ here n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  linarith only [e₀,mul_le_mul_of_nonneg_left r nn,
    mul_le_mul_of_nonneg_right (TreeVolume.boundsR F.base w.β).1 e₀]

end
end CoulombR12.DoubleLaunch
