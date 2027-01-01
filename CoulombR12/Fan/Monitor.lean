import CoulombR12.Fan.Layers

/-! The size and number of target pieces are chosen before n. Larger choices and smaller positive lags remain admissible. -/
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

open Sync
variable {e₀ : LocalEdge P}

open CoulombR3.Section3.Stop (Decay)
variable {w₁ : Weights} {S : Threshold w₁ (Initial.law F.extended)}
    {w₀ : ℕ → Monitor.Targets} {J₀ : ℕ → Set PhasePoint}

lemma rightOK.more (g : D₀ ≤ D) (q : m ≤ k) (h : rightOK F D₀ m n s Z) :
    rightOK F D k n s Z := by
  obtain ⟨v,a,b⟩ := h
  exact ⟨v,enlarge g q (by unfold LaunchTest.fine; positivity) a,b⟩

lemma TargetClass.more (t : TargetClass F L D₀ m) (g : D₀ ≤ D) (q : m ≤ k) :
    TargetClass F L D k :=
  ⟨t.dn.trans g,fun n s h z a => (t.free n s h z a).more g q,
    fun n e v => (t.net n e v).more g q⟩

def monitors (F : FlowData a T) (S : Threshold w₁ (Initial.law F.extended))
    (c d D : ℝ) (k n : ℕ) : Monitor.Targets :=
  ⟨shell F S c 2 n,F.c₀+3*c,d/2,D,k⟩

lemma valid (v : Layers F S c) (t : TargetClass F (F.c₀+3*c) D k) (d : ℝ) (n : ℕ) :
    (monitors F S c d D k n).Valid :=
  ⟨v.range n 2 (by decide),t.dn⟩

lemma buffered (v : Layers F S c) (t : TargetClass F (F.c₀+3*c) D k)
    (d : ℝ) (a : ∀ᶠ n in atTop, Initial.Region F S c n (J₀ n)) :
    ∀ᶠ n in atTop, Region F (J₀ n) d (monitors F S c d D k n) n := by
  filter_upwards [v.fit,a] with n f g
  refine ⟨valid v t d n,rfl,?_,fun z hz => f z (g.sub hz),t⟩
  exact g.sub.trans ((Initial.inner_bound F S n).trans
    (closedBall_subset_closedBall (show F.c₀ ≤ F.c₀+3*c by linarith [v.cp])))

def sepLag (F : FlowData a T) := min 1 (Initial.lag F)
lemma sepLag_pos (F : FlowData a T) : 0 < sepLag F :=
  lt_min zero_lt_one (Initial.lag_pos F)

def speedCap (B : IntervalBackground) :=
  max (B.C0+B.Emax) (TestGroup.gmConst (bulkKStar β₀) 1 B.C0 B.Emax)

theorem cap_nn (B : IntervalBackground) : 0 ≤ speedCap B :=
  (add_nonneg (zero_le_one.trans B.hC0) (show 0 ≤ B.Emax by linarith [B.hEmax])).trans (le_max_left ..)

theorem inputs (p : Initial.fineMark ψ) (dp : 0 < d) (l : d ≤ sepLag F)
    (v : ∀ᶠ n in atTop, Initial.Region F S c n (J₀ n)) :
    ∀ᶠ n in atTop, Input F (J₀ n) (speedCap F.extended) d ψ n := by
  have b : 2*d ≤ Local.localTime F.extended.L0 := by
    have h := l.trans (min_le_right ..)
    have t := cell_spec F.extended.hT F.extended.hL0
    change d ≤ cell F.extended.T F.extended.L0 / 2 at h
    linarith [t.1,t.2.2]
  filter_upwards [Initial.net F p S c,v,
    budget F (R:=speedCap F.extended) (le_max_left ..) dp (l.trans (min_le_left ..)) b]
    with n a e q
  exact ⟨q,e.meas,fun z => mark_price q.toPrices e.meas (a e z)⟩

end
end CoulombR12.Fan
