import CoulombR12.Fan.Targets
import CoulombR12.Fan.Distinct

/-! Transferring the first launch test to a deterministic member of the shorter directory. The test is used at the actual stopped sample, including equality. -/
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
open CoulombR12.Exceptional.Application

open Passages CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x₀ : Free n} {W₀ : Monitor.Targets}
    {Z₀' : ℝ} {Λ : Finset ℝ} {u₀ : Graph.Settings} {r₁ : Coordinates.Range}

structure Ready (F : FlowData a T) (R D₀ d : ℝ) (n : ℕ) : Prop where
  large : 1 ≤ (n:ℝ)
  size : TestGroup.gmConst (bulkKStar β₀) 1 F.extended.C0 F.extended.Emax ≤ R
  room : D₀*inner n ≤ radius n
  small : inner n ≤ Real.sqrt (scale n)
  allowance : ∀ e, Net F.extended n e → e.left ≠ e.right →
    volume.real (together e.time (scope n R) (left e) (right e)) ≤ Fan.allowance n
  fit : growth F.toDensity*(2*(swept R*radius n))+radius n ≤ LaunchTest.fine n
  lag : 0 < d

theorem ready (F : FlowData a T) (R D₀ : ℝ)
    (g : TestGroup.gmConst (bulkKStar β₀) 1 F.extended.C0 F.extended.Emax ≤ R)
    (rn : 0 ≤ R) (dp : 0 < d) :
    ∀ᶠ n : ℕ in atTop, Ready F R D₀ d n := by
  filter_upwards [eventually_ge_atTop (1:ℕ),distinct F.extended rn,
    absorb D₀ (show -(1/2:ℝ)+2*γ₀ < -1/2+2*ud by norm_num [γ₀,ud]),
    absorb (growth F.toDensity*(2*swept R)+1)
      (show -1/2+2*ud < -(0.499:ℝ) by norm_num [ud])] with n h a i p
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have j := zero_lt_one.trans_le l
  refine ⟨l,g,i,?_,a,?_,dp⟩
  · rw [scale,Real.sqrt_eq_rpow,←Real.rpow_mul j.le]
    exact Real.rpow_le_rpow_of_exponent_le l (by norm_num [γ₀])
  · refine le_trans (le_of_eq ?_) p
    unfold radius
    ring

structure Region (F : FlowData a T) (J : Set PhasePoint) (d : ℝ) (W : Monitor.Targets)
    (n : ℕ) : Prop where
  valid : W.Valid
  lag : W.d = d/2
  small : J ⊆ closedBall 0 W.L
  room : LaunchTest.buffer J W.K (LaunchTest.fine n)
  target : TargetClass F W.L W.D W.pieces

structure Checked (F : FlowData a T) (w : Monitor.Targets) (x : Free n) (P : GroupSystem n) : Prop where
  orbit : Strong.IsOrbit F.extended x.val P.t₁ P
  launch : ∀ i, LaunchTest.test F.toDensity w.K w.L w.d w.D w.pieces (LaunchTest.fine n)
    (LaunchTest.actual F.origin.2 i x) P.t₁ ≤ LaunchTest.tolerance n

lemma Checked.actual (o : Checked F W₀ x₀ P) (i : Fin n) (ht : t ∈ Icc 0 P.t₁) :
    LaunchTest.actual F.origin.2 i x₀ t = P.x i t := by
  rw [LaunchTest.actual_apply _ _ _ (show t ∈ Icc 0 T from ⟨ht.1,ht.2.trans o.orbit.2.1⟩),
    ← o.orbit.input, ← o.orbit.physical.realized ht]
  rfl

lemma checked (o : Monitor.Stopped F r₁ u₀ D Z₀' Λ W₀ hn hc x₀) :
    Checked F W₀ x₀ P := ⟨o.orbit,fun i => (o.launch i).1⟩

theorem pass (p : Ready F R D₀ d n) (b : Region F J d W₀ n)
    (o : Checked F W₀ x₀ P)
    (_v : Net F.extended n e)
    (l : Match F.extended u₀.A D₀ P x₀.val i j e)
    (z : rightOK F W₀.D W₀.pieces n e.time Z) :
    Launch F J e.time (radius n) R d (LaunchTest.tolerance n) (left e) Z := by
  obtain ⟨Z₀,a,y⟩ := z
  let X := LaunchTest.actual F.origin.2 i x₀
  refine ⟨⟨X,Z₀,W₀.K,W₀.L,W₀.D,LaunchTest.fine n,W₀.pieces,b.valid.range,?_,p.fit,?_,y,a,?_⟩⟩
  · intro u hu t ht
    exact b.room u hu t (ht.trans (le_trans (le_add_of_nonneg_right
      (radius_pos (zero_lt_one.trans_le p.large)).le) p.fit))
  · intro t ht
    change dist ((left e) t).1 (LaunchTest.actual F.origin.2 i x₀ t) ≤ _
    rw [o.actual i (Icc_subset_Icc le_rfl l.before ht),dist_eq_norm]
    exact ((l.start t ht).1).trans p.room
  · rw [←b.lag]
    exact (LaunchTest.monotone _ _ _ _ _ _ _ _ l.before).trans (o.launch i)

theorem accepted (p : Ready F R D₀ d n) (b : Region F J d W₀ n)
    (o : Checked F W₀ x₀ P)
    (v : Net F.extended n e)
    (l : Match F.extended u₀.A D₀ P x₀.val i j e)
    (k : ℕ) (t : k = 0 → i ≠ j) : admit F J R d n e k := by
  have h := fixed (B:=F.extended) v.2.1.1 v.2.2 v.1 p.size v.2.1.2
    (scale_pos (zero_lt_one.trans_le p.large)) p.small
  exact ⟨⟨v.2.1,h _,h _,pass p b o v l (b.target.net n e v),fun z hz =>
      pass p b o v l (b.target.free n _ v.2.1.2 _ (b.small hz))⟩,
    fun m => p.allowance e v (fun g => t m (l.same.mp g))⟩

end
end CoulombR12.Fan
