import CoulombR12.Restore.Scale

/-! The full first inequality in encounter:diam, with an additional allowance for every cut interaction. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restore
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restoration (dx kick_cont kick_le small_norm)
open PinMoment (pathIntegral)
variable {V : Set H.verts} {L : ℝ}

open Restoration (width width_nn Bridges count_trail linkAt no_repeat deleted_bill Close segment backwards
  edge_eq dv err_c phase_nn apart)
variable {X M₀ u₀ : ℝ} {J₀ : SimpleGraph H.verts}

open PinMoment (hν)
variable {E G H₀ R₁ : ℝ}

theorem paid_bound (p : Scales.Tiny w ε) (hr : r ≤ w.g)
    (tiny : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1)
    (large : Scales.maximum w ≤ η) (hm : 1 ≤ M) (d₀ : 0 < D) (n₁ : 1 < (n:ℝ))
    (b₀ : Bound w cal r M D n) (a : 0 ≤ Y) (l : 0 ≤ L) :
    fee w cal r M η D L Y n ≤ (n:ℝ)^loss B w r * baseError w r η L Y n := by
  let G := unit w r n
  let E := baseError w r η L Y n
  let J := Pruning.cells B
  have gn : 3 ≤ G := b₀.three
  have g : 1 ≤ G := by linarith only [gn]
  have gp := zero_le_one.trans g
  have hn := zero_lt_one.trans n₁
  have r₁ : 0 ≤ (n:ℝ)^(-last w r)*Y := by positivity
  have r₂ : R η n ≤ E := (le_add_of_nonneg_right l).trans (le_add_of_nonneg_right r₁)
  have r₃ : (n:ℝ)^(-last w r)*Y ≤ E := le_add_of_nonneg_left (add_nonneg (Rp η hn).le l)
  have e := (Rp η hn).le.trans r₂
  have p' := mul_nonneg gp e
  have m := rowBound (η:=η) (r:=r) hn (width_nn d₀ n₁) a l b₀.small
  let X := G*E
  let U := (G^5)^J*X
  have x : E ≤ X := le_mul_of_one_le_left e g
  have u : X ≤ U := le_mul_of_one_le_left p' (one_le_pow₀ (one_le_pow₀ g))
  have up := p'.trans u
  have maj : G * U ≤ (n:ℝ)^loss B w r * E := by
    rw [show G * U = (G * ((G^5)^J*G))*E by unfold U X; ring]
    exact mul_le_mul_of_nonneg_right (toPower n₁.le) e
  apply le_trans _ maj
  refine max_le (m.trans (u.trans (le_mul_of_one_le_left up g))) (max_le ?_ (max_le ?_ ?_))
  · have sc : hν (Scales.params w r) n * Y ≤ X := by
      have q := (room w r).2.2.1
      unfold band at q
      exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le n₁.le (by linarith only [q] :
          -(Scales.params w r).nu ≤ -last w r)) a).trans (r₃.trans x)
    exact (angleBound B (Insertion.constant_nn cal hm) m sc).trans
      (mul_le_mul b₀.angle u p' gp)
  · have y := fastBound n₁.le ((gap p hr tiny).2.trans large) b₀.fast
    have v := (y.trans (mul_le_mul_of_nonneg_left r₂ gp)).trans u
    exact (add_le_add (m.trans u) (mul_le_mul_of_nonneg_left v (by norm_num))).trans
      (by linarith only [mul_le_mul_of_nonneg_right gn up])
  · rw [level_eq w r hn.le]
    exact (slowBound cal g b₀.block p' m (r₃.trans x)).trans
      (mul_le_mul_of_nonneg_right b₀.slow up)


end
end CoulombR12.Restore
